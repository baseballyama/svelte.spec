<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, []);
</script>

{#await t("c", () => c)}{#await t("a", () => a)}{#if t("c > 1", () => c > 1)}{t("c", () => c)} {t("a", () => a)} {:else if t("!a", () => !a)}<b data-v={t("a", () => a)}>{t("c", () => c)}</b>{:else if t("c", () => c)}{t("a", () => a)} {:else}<b>{t("c", () => c)}</b>{/if}{#each t("xs", () => xs) as x1}{t("c", () => c)} {t("a", () => a)} {:else}<b data-v={t("a", () => a)}>{t("a", () => a)}</b>{/each}{:then y1}<b><b data-v={t("a", () => a)}>{t("y1", () => y1)}</b>{t("a", () => a)} </b>{#each t("xs", () => xs) as x1 (t("n.x", () => n.x))}{t("y1", () => y1)} {:else}{t("c", () => c)} {t("c", () => c)} {/each}{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}{:then z2}{#if t("z2 > 1", () => z2 > 1)}{t("c", () => c)} {:else if t("z2", () => z2)}{#each t("xs", () => xs) as x2}<b>{t("a", () => a)}</b><b data-v={t("x2", () => x2)}>{t("a", () => a)}</b>{/each}{#key t("n.x", () => n.x)}<b>{t("z2", () => z2)}</b><b>{t("z2", () => z2)}</b>{/key}{/if}<b data-v={t("z2", () => z2)}>{#await t("p1", () => p1)}{t("z2", () => z2)} <b>{t("z2", () => z2)}</b>{:then x1}<b data-v={t("z2", () => z2)}>{t("x1", () => x1)}</b>{t("z2", () => z2)} {:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}</b>{:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}{#if t("!c", () => !c)}{#await t("c", () => c)}{#each t("xs", () => xs) as x2 (t("x2", () => x2))}{t("a", () => a)} {:else}<b>{t("c", () => c)}</b><b data-v={t("c", () => c)}>{t("a", () => a)}</b>{/each}<b><b>{t("a", () => a)}</b></b>{:then y1}<b>{t("y1", () => y1)} </b>{/await}{/if}
