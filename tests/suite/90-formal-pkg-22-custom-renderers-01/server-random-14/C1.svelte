<svelte:options customRenderer={null} />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<svelte:head><meta name="m1" content={a} /></svelte:head>{#key a}{#key a}<C2 a={2} b="p1" />{/key}{/key}<div title={a}><section><C3 a={a} /><section>t1a{b}</section></section></div>{@render children?.()}<C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
