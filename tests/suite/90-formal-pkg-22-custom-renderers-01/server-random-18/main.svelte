<script>
	import C1 from "./C1.svelte";
	import C5 from "./C5.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head>{#each [] as x}<C5 a={1} b="p0"><div>t0a{"m"}</div><div title={1}>t0b{"m"}</div></C5><div>t0c{x}</div>{/each}<C1 a={1} />
