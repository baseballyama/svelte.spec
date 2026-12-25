<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head><C1 a={3 + 4} b="p0" /><C1 a={1} />
