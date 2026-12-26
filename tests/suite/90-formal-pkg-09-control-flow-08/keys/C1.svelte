<script>
	import { t } from './rt.js';
	let { xs } = $props();
</script>

{#each t("xs", () => xs) as x (t("x", () => x))}{t("x", () => x)};{/each}
