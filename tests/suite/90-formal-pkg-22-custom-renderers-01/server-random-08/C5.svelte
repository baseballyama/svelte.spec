<svelte:options customRenderer="./gl.js" />
<script>
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
<svelte:boundary>{#each [] as x}<C6 a={3 + 4} b="p5" /><mesh>t5a{x}</mesh>{/each}</svelte:boundary><mesh><box><C6 a={a} b="p5" /></box></mesh><mesh><mesh><box>t5b{b}</box><C6 a={3 + 4} b="p5" /></mesh></mesh><C6 a={1} />
<style>
	:global(.x) { --mark: c5; }
</style>
