<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, ["first"]);
</script>

{#if t("!a", () => !a)}{t("c", () => c)} {#await t("p1", () => p1)}{#key t("a", () => a)}<b data-v={t("a", () => a)}>{t("c", () => c)}</b>{t("c", () => c)} {/key}{:then y1}{#key t("c", () => c)}<b data-v={t("y1", () => y1)}>{t("c", () => c)}</b>{/key}{#if t("c", () => c)}<b>{t("c", () => c)}</b><b>{t("c", () => c)}</b>{:else if t("!a", () => !a)}{t("a", () => a)} {:else if t("!c", () => !c)}{t("y1", () => y1)} {/if}{/await}{:else if t("c", () => c)}{#key t("n.x", () => n.x)}{#if t("c > 1", () => c > 1)}<b data-v={t("c", () => c)}>{t("c", () => c)}</b><b>{t("a", () => a)}</b>{:else}{t("c", () => c)} {/if}{/key}{#key t("a", () => a)}<b>{t("c", () => c)} </b>{#if t("a", () => a)}<b data-v={t("c", () => c)}>{t("a", () => a)}</b>{t("c", () => c)} {:else if t("c", () => c)}<b>{t("c", () => c)}</b>{:else if t("a", () => a)}{t("c", () => c)} {:else}{t("a", () => a)} <b data-v={t("c", () => c)}>{t("a", () => a)}</b>{/if}{/key}{/if}
