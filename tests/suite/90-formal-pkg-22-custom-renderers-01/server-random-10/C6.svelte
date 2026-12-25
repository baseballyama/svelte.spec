<svelte:options customRenderer="./gl.js" />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s6 " + a);
</script>
<mesh>t6a{a}</mesh><svelte:boundary><box>t6b{a}</box><box><box>t6c{b}</box></box></svelte:boundary><mesh>t6d{b}</mesh>
<style>
	:global(.x) { --mark: c6; }
</style>
