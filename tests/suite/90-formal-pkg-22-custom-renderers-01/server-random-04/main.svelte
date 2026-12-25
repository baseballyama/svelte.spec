<svelte:options customRenderer={null} />
<script>
	import C1 from "./C1.svelte";
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	console.log("s0 " + 1);
</script>
<svelte:head><meta name="m0" content={1} /></svelte:head><C4 a={2} b="p0" />{@html "<i>h0</i>"}{#if 1 < 3}{#if 1 < 4}<C4 a={1} b="p0" /><section>t0a{1}</section>{:else}<C1 a={2} b="p0" />{/if}<C3 a={2} b="p0" />{/if}<C1 a={1} />
<style>
	:global(.x) { --mark: c0; }
</style>
