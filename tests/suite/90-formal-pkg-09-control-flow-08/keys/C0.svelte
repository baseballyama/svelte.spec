<script>
	import { t } from './rt.js';
	let { a, n, xs } = $props();
</script>

{#key t("n.x", () => n.x)}{t("a", () => a)}{#each t("xs", () => xs) as x (t("n.x.y", () => n.x.y))}<b>{t("x", () => x)}</b>{:else}none{/each}{/key}{#each t("xs", () => xs) as { k, v } (t("k", () => k))}{#key t("k.v.w", () => k.v.w)}<i>{t("v", () => v)}</i>{/key}{#each t("xs", () => xs) as y (t("y", () => y))}.{/each}{/each}
