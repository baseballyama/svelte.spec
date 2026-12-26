<script>
	import { host, t } from './rt.js';
	let { f, n } = $props();
	const p0 = host(0, ["second","first"]);
	const p1 = host(1, []);
</script>

a{#await t("f ? p0 : n", () => f ? p0 : n)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{/await}{#await t("p1", () => p1)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{/await}z
