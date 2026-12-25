<svelte:options customRenderer="./gl.js" />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<mesh>t3a{a}</mesh><svelte:boundary><mesh>t3b{a}</mesh><mesh>t3c{a}</mesh></svelte:boundary><mesh title={a}><mesh>t3d{b}</mesh></mesh>
