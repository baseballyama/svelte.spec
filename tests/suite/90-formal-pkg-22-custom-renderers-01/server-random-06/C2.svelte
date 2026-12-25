<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:boundary><box>t2a{b}</box></svelte:boundary>{#key a}{#key a}<box>t2b{a}</box><mesh>t2c{a}</mesh>{/key}<mesh>t2d{a}</mesh>{/key}{@render children?.()}<C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
