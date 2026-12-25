<svelte:options customRenderer={null} />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<svelte:head><meta name="m1" content={a} /></svelte:head>{#if a < 2}{#key a}<C3 a={2} />{/key}{/if}<div>t1a{b}</div><C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
