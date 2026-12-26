<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, []);
</script>

{t("a", () => a)} {#await t("p1", () => p1)}{#await t("a ? c : p2", () => a ? c : p2) then y1}<b><b>{t("y1", () => y1)}</b><b data-v={t("c", () => c)}>{t("y1", () => y1)}</b></b>{/await}{:then z1}{t("c", () => c)} {#await t("c ? a : p2", () => c ? a : p2)}{#await t("z1 ? a : p2", () => z1 ? a : p2) then x1}{t("a", () => a)} {t("a", () => a)} {:catch e}<u>{t("'caught'", () => 'caught')}</u>{/await}{:then y1}{#if t("n.x", () => n.x)}<b>{t("z1", () => z1)}</b>{t("a", () => a)} {:else if t("z1 > 1", () => z1 > 1)}<b data-v={t("a", () => a)}>{t("a", () => a)}</b>{:else if t("y1", () => y1)}<b>{t("y1", () => y1)}</b>{t("y1", () => y1)} {/if}{#key t("n.x", () => n.x)}{t("z1", () => z1)} {t("y1", () => y1)} {/key}{/await}{/await}
