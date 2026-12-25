<svelte:options customRenderer="./gl.js" />
<script>
	import C3 from "./C3.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:boundary>{#each [1, 2] as x}<box>t2a{x}</box>{:else}t2b{a}{/each}{#each [] as x}<mesh>t2c{x}</mesh><C5 a={3 + 4} b="p2" />{/each}</svelte:boundary><mesh>t2d{b}</mesh><C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
