<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, []);
</script>

{#if t("c", () => c)}{#each t("xs", () => xs) as y1 (t("y1", () => y1))}{#await t("y1", () => y1)}<b data-v={t("c", () => c)}>{t("y1", () => y1)}</b>{:then x1}<b>{t("x1", () => x1)}</b>{/await}{/each}{:else if t("a", () => a)}{#key t("n.x", () => n.x)}{#if t("c", () => c)}<b>{t("c", () => c)}</b>{t("c", () => c)} {:else if t("!a", () => !a)}{t("a", () => a)} {t("a", () => a)} {:else if t("!a", () => !a)}{t("a", () => a)} {:else}{t("a", () => a)} {/if}{#if t("a > 1", () => a > 1)}{t("a", () => a)} {:else if t("n.x", () => n.x)}<b data-v={t("a", () => a)}>{t("c", () => c)}</b>{/if}{/key}{:else if t("a", () => a)}{#key t("c", () => c)}{#if t("n.x", () => n.x)}{t("a", () => a)} <b data-v={t("c", () => c)}>{t("c", () => c)}</b>{:else if t("n.x", () => n.x)}{t("a", () => a)} {:else if t("c", () => c)}{t("a", () => a)} <b data-v={t("c", () => c)}>{t("c", () => c)}</b>{:else}<b data-v={t("a", () => a)}>{t("a", () => a)}</b>{/if}{/key}{:else}{#key t("c", () => c)}{#each t("xs", () => xs) as x1 (t("x1", () => x1))}{t("c", () => c)} {/each}{/key}{/if}<b>{#await t("a ? p0 : c", () => a ? p0 : c)}<b><b data-v={t("c", () => c)}>{t("c", () => c)}</b>{t("c", () => c)} </b>{:then y1}{#if t("n.x", () => n.x)}{t("c", () => c)} {:else}{t("c", () => c)} {/if}{#key t("y1", () => y1)}<b data-v={t("y1", () => y1)}>{t("c", () => c)}</b>{t("c", () => c)} {/key}{/await}</b>
