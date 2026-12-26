<script>
	import { host, t } from './rt.js';
	const p0 = host(0, [{"throw":"thrown"}]);
	const p1 = host(1, []);
</script>

<svelte:boundary>{#await t("p1", () => p1)}{#await t("p0", () => p0)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{/await}{:then v}<b>{t("v", () => v)}</b>{/await}{t("'later'", () => 'later')}</svelte:boundary>
