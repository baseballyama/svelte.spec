<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:boundary>{#each [3] as x}<box>t2a{b}</box>{/each}</svelte:boundary>{#each [] as x}<box><mesh>t2b{a}</mesh><box>t2c{x}</box></box>{/each}{@render children?.()}<C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
