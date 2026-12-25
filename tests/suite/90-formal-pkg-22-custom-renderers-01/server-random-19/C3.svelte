<svelte:options customRenderer="./gl.js" />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<svelte:boundary><box>t3a{b}</box><box><mesh>t3b{a}</mesh><box>t3c{a}</box></box></svelte:boundary>
<style>
	:global(.x) { --mark: c3; }
</style>
