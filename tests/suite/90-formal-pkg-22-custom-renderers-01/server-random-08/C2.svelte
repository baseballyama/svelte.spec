<svelte:options customRenderer={null} />
<script>
	import C3 from "./C3.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:head><meta name="m2" content={a} /></svelte:head><C5 a={2}><section>t2a{a}</section></C5><div title={b}><section><div title={a}>t2b{a}</div></section><div title={a}><C5 a={2} b="p2" /><div>t2c{a}</div></div></div>{@render children?.()}<C3 a={1} />
