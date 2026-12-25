<svelte:options customRenderer="./renderer.js" />
<script>
	import C3 from "./C3.svelte";
</script>
<box>C2</box><C3 />
<style>
	:global(.x) { --mark: C2; }
</style>
