<svelte:options customRenderer={null} />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<div title={a}><div title={a}><C6 a={2} b="p1" /></div></div><div><div title={b}><section title={b}>t1a{a}</section></div><C3 a={2} b="p1" /></div>{@render children?.()}<C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
