<svelte:options customRenderer={null} />
<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<svelte:head><meta name="m4" content={a} /></svelte:head><div title={a}>{#key a}<div>t4a{b}</div>{/key}<section><section>t4b{a}</section></section></div>{@render children?.()}<C5 a={1} />
<style>
	:global(.x) { --mark: c4; }
</style>
