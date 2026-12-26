<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, ["first"]);
</script>

{#await t("p1", () => p1)}{#await t("c ? c : p2", () => c ? c : p2) then y1}{#if t("n.x", () => n.x)}{t("a", () => a)} {/if}{#if t("y1", () => y1)}{t("a", () => a)} {:else}<b>{t("c", () => c)}</b><b>{t("c", () => c)}</b>{/if}{/await}{:then z1}{#await t("z1", () => z1) then y2}{t("y2", () => y2)} {/await}{t("a", () => a)} {/await}
