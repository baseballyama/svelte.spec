<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
</script>
<div>C1</div><p><C2 /></p><C2 /><C3 />
<style>
	:global(.x) { --mark: C1; }
</style>
