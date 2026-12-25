<svelte:options customRenderer="./renderer.js" />
<script>
	import C2 from "./C2.svelte";
	import C4 from "./C4.svelte";
</script>
<box>C1</box><p><C2 /></p><C2 /><p><C4 /></p><C4 />
<style>
	:global(.x) { --mark: C1; }
</style>
