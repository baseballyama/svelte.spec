<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, []);
</script>

{#await t("c ? a : p2", () => c ? a : p2)}<b>{#each t("xs", () => xs) as x2}{t("x2", () => x2)} {t("c", () => c)} {/each}{#if t("c", () => c)}<b>{t("c", () => c)}</b>{:else if t("a", () => a)}{t("c", () => c)} <b data-v={t("a", () => a)}>{t("a", () => a)}</b>{/if}</b>{:then z1}{#if t("n.x", () => n.x)}{#if t("c", () => c)}<b>{t("z1", () => z1)}</b><b data-v={t("a", () => a)}>{t("a", () => a)}</b>{:else if t("a", () => a)}{t("a", () => a)} {/if}{#if t("z1", () => z1)}<b>{t("a", () => a)}</b>{t("z1", () => z1)} {:else}{t("z1", () => z1)} {/if}{/if}{/await}
