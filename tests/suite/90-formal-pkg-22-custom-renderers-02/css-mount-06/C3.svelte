<svelte:options customRenderer="./renderer.js" />
<script>
	import C4 from "./C4.svelte";
</script>
<box>C3</box><p><C4 /></p><C4 />
<style>
	:global(.x) { --mark: C3; }
</style>
