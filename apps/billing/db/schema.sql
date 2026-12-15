-- Billing accounts as a database stores them (SQLite, STRICT).
--
-- This table is the schema the TypeScript adapter in
-- host/ts/account_adapter.ts maps to Billing.Account: the scalar fields are
-- columns, and the nested values (Subscription, List Invoice) are canonical
-- JSON text. host/ts/schema_check.ts fails when this file and the adapter
-- disagree (ask for it in the host's CI).
CREATE TABLE accounts (
  id                TEXT    PRIMARY KEY,
  currency          TEXT    NOT NULL CHECK (currency IN ('usd', 'eur', 'gbp')),
  tax_region        TEXT    NOT NULL,
  tax_bps           INTEGER NOT NULL CHECK (tax_bps >= 0),
  tax_mode          TEXT    NOT NULL CHECK (tax_mode IN ('exclusive', 'inclusive')),
  credit_cents      INTEGER NOT NULL CHECK (credit_cents >= 0),
  subscription_json TEXT    NOT NULL,
  invoices_json     TEXT    NOT NULL,
  next_number       INTEGER NOT NULL CHECK (next_number >= 0),
  today             INTEGER NOT NULL CHECK (today >= 0)
) STRICT;
