<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, []);
</script>

{#await t("c ? c : p2", () => c ? c : p2)}{#key t("n.x", () => n.x)}{#await t("p1", () => p1)}{t("c", () => c)} <b>{t("a", () => a)}</b>{:then x2}<b data-v={t("x2", () => x2)}>{t("a", () => a)}</b>{t("c", () => c)} {:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}{t("c", () => c)} {/key}{:then z1}<b data-v={t("z1", () => z1)}>{#key t("a", () => a)}<b>{t("z1", () => z1)}</b><b data-v={t("z1", () => z1)}>{t("a", () => a)}</b>{/key}{#if t("z1", () => z1)}<b>{t("c", () => c)}</b>{:else if t("a", () => a)}{t("z1", () => z1)} {:else if t("c", () => c)}{t("z1", () => z1)} {:else}<b>{t("c", () => c)}</b>{t("z1", () => z1)} {/if}</b>{#key t("n.x", () => n.x)}<b><b>{t("z1", () => z1)}</b></b>{#if t("n.x", () => n.x)}<b>{t("a", () => a)}</b>{t("c", () => c)} {:else}<b data-v={t("a", () => a)}>{t("a", () => a)}</b>{/if}{/key}{/await}
