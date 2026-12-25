<script>
	import C2 from "./C2.svelte";
	import C5 from "./C5.svelte";
</script>
<div>C1</div><p><C2 /></p><C2 /><C5 />
<style>
	:global(.x) { --mark: C1; }
</style>
