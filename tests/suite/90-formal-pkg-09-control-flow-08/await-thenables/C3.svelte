<script>
	import { host, t } from './rt.js';
	let { f, xs } = $props();
	const p0 = host(0, ["first"]);
	const p1 = host(1, []);
</script>

{#if t("f", () => f)}{#await t("p0", () => p0)}<i>{t("'pending'", () => 'pending')}</i>{:then v}<b>{t("v", () => v)}</b>{/await}{:else}{#each t("xs", () => xs) as x}{#await t("x ? p1 : x", () => x ? p1 : x)}{t("x", () => x)}{:then v}<b>{t("v", () => v)}</b>{/await}{/each}{/if}
