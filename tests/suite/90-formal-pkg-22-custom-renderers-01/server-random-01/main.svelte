<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	console.log("s0 " + 1);
</script>
{#each [1, 2] as x}{#key 1}<div>t0a{"m"}</div><C2 a={1} />{/key}{:else}t0b{"m"}{/each}<section title={1}><C1 a={3 + 4} b="p0"><C3 a={1} b="p0" /><C3 a={1} b="p0" /></C1></section><C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
