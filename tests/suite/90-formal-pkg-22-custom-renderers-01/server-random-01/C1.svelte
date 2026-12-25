<svelte:options customRenderer="./gl.js" />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<mesh>{#key a}<C3 a={3 + 4} b="p1" /><C3 a={2} b="p1" />{/key}<box>t1a{a}</box></mesh><C2 a={1} />
