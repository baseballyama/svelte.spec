<script>
	import { host, t } from './rt.js';
	let { a, c, n, xs } = $props();
	const p0 = host(0, ["second"]);
	const p1 = host(1, []);
	const p2 = host(2, ["first"]);
</script>

<b>{t("a", () => a)} {#each t("xs", () => xs) as y1}{t("y1", () => y1)} {/each}</b>{#await t("c ? c : p2", () => c ? c : p2) then z1}{#each t("xs", () => xs) as y1 (t("n.x", () => n.x))}{#if t("n.x", () => n.x)}{t("z1", () => z1)} {/if}{#each t("xs", () => xs) as x1 (t("x1", () => x1))}{t("a", () => a)} {/each}{:else}{#if t("n.x", () => n.x)}{t("z1", () => z1)} <b data-v={t("a", () => a)}>{t("z1", () => z1)}</b>{/if}{/each}{/await}
