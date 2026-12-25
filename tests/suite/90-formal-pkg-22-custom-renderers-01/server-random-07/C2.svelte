<svelte:options customRenderer="./gl.js" />
<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:boundary><box><C3 a={2} b="p2" /></box><C3 a={3 + 4} /></svelte:boundary><box title={b}><mesh>t2a{a}</mesh><box title={b}><C3 a={a} /><C3 a={a} b="p2" /></box></box><box>t2b{a}</box><C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
