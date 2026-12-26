<script>
	import { t } from './rt.js';
	let { a, b, c } = $props();
</script>

<p>{#if t("a", () => a)}{#if t("b", () => b)}b1{:else}{t("c", () => c)}{/if}{:else if t("c", () => c)}{t("'c'", () => 'c')}{#if t("b", () => b)}b2{/if}{:else}<i>{t("b", () => b)}</i>{/if}</p>
