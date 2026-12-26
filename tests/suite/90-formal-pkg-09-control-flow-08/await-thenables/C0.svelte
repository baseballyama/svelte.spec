<script>
	import { host, t } from './rt.js';
	const p0 = host(0, ["second","second"]);
</script>

<p>{#await t("p0", () => p0)}<i>{t("'pending'", () => 'pending')}</i>{/await}</p><p>{#await t("p0", () => p0)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{/await}</p><p>{#await t("p0", () => p0)}<i>{t("'pending'", () => 'pending')}</i>{:then}done{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p><p>{#await t("p0", () => p0)}<i>{t("'pending'", () => 'pending')}</i>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p><p>{#await t("p0", () => p0) then v}<b>{t("v", () => v)}</b>{/await}</p><p>{#await t("p0", () => p0) then v}<b>{t("v", () => v)}</b>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p><p>{#await t("p0", () => p0) catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</p>
