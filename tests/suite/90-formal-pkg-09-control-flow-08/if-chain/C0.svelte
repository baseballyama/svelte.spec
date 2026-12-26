<script>
	import { t } from './rt.js';
	let { a, b, c } = $props();
</script>

{#if t("a", () => a)}b1{:else if t("b", () => b)}b2{:else if t("c.x", () => c.x)}b3{:else}b4{/if}
