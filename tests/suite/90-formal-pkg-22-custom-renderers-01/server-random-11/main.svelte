<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C4 from "./C4.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head><section><div>t0a{"m"}</div><C1 a={3 + 4} b="p0" /></section>{@html "<i>h0</i>"}{#if 1 < 4}{#each [] as x}<C4 a={3 + 4} b="p0" /><div>t0b{x}</div>{/each}<C1 a={3 + 4} b="p0" />{:else}{#key 1}{@html "<i>h0</i>"}{/key}{@html "<i>h0</i>"}{/if}<C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
