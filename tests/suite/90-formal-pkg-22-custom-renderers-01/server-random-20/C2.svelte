<svelte:options customRenderer={null} />
<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<div><section>t2a{b}</section>{@html "<i>h2</i>"}</div>{#key a}<C3 a={3 + 4} b="p2" />{/key}{@render children?.()}<C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
