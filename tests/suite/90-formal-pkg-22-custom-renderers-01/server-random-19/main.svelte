<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head>{#if 1 < 3}<C2 a={1} b="p0"><C3 a={1} b="p0" /><C3 a={2} b="p0" /></C2>{/if}{#key 1}<div>t0a{"m"}</div>{/key}{#each [1, 2] as x}{#each [1, 2] as x}<section>t0b{x}</section>{:else}t0c{x}{/each}{/each}<C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
