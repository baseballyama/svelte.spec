<script>
	import { t } from './rt.js';
	let { o } = $props();
</script>

{#await t("o", () => o)}<i>{t("'pending'", () => 'pending')}</i>{:then { x, y = 7 }}{t("x", () => x)}/{t("y", () => y)}{/await}
