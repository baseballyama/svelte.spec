<svelte:options customRenderer="./renderer.js" />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
</script>
<box>C1</box><p><C2 /></p><C2 /><C3 />
<style>
	:global(.x) { --mark: C1; }
</style>
