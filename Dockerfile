FROM python:3.12-slim

ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1 \
    IEATAPPLE_HOST=0.0.0.0 \
    IEATAPPLE_DATA_DIR=/tmp/data \
    IEATAPPLE_DB_PATH=/tmp/ieatapple.db \
    IEATAPPLE_BACKUP_REPO=amrane2k/ieatapple-db

WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

COPY server.py .

EXPOSE 7860

CMD ["python", "server.py"]
