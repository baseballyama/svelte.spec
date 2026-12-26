<script>
	import { t } from './rt.js';
	let { o } = $props();
</script>

a{#await t("o.p.q", () => o.p.q)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}
