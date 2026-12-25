<svelte:options customRenderer="./renderer.js" />
<script>
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
</script>
<box>C2</box><C3 /><p><C4 /></p><C4 />
<style>
	:global(.x) { --mark: C2; }
</style>
