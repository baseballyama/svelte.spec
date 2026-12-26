<script>
	import { t } from './rt.js';
	let { a, b } = $props();
</script>

{#if t("a", () => a)}b1{:else if t("b", () => b)}b2{/if}
