<svelte:options customRenderer="./gl.js" />
<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<C3 a={3 + 4} b="p2" /><C3 a={1} />
