<script>
	import { host, t } from './rt.js';
	const p0 = host(0, {"promise":"pending"});
	const p1 = host(1, {"promise":"fulfilled"});
	const p2 = host(2, {"promise":"rejected"});
</script>

{#await t("p0", () => p0)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}{#await t("p0", () => p0) then v}<b>{t("v", () => v)}</b>{/await}{#await t("p1", () => p1)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}{#await t("p1", () => p1) then v}<b>{t("v", () => v)}</b>{/await}{#await t("p2", () => p2)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}{#await t("p2", () => p2) then v}<b>{t("v", () => v)}</b>{/await}
