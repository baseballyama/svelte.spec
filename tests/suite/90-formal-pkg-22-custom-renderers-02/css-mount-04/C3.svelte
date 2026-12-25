<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
</script>
<div>C3</div><C4 /><p><C5 /></p><C5 />
<style>
	:global(.x) { --mark: C3; }
</style>
