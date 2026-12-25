<svelte:options customRenderer={null} />
<script>
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:head><meta name="m2" content={a} /></svelte:head><C3 a={a} />{#if a < 2}<div title={a}><C4 a={a} /><C4 a={3 + 4} b="p2" /></div><div><C4 a={3 + 4} /></div>{/if}<C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
