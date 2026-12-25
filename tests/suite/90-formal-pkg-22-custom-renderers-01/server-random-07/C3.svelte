<svelte:options customRenderer="./gl.js" />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<mesh title={b}><mesh>t3a{a}</mesh></mesh><box><mesh title={b}><mesh>t3b{b}</mesh><mesh title={a}>t3c{a}</mesh></mesh><box>t3d{a}</box></box>{#if a < 1}<box><mesh>t3e{b}</mesh></box><mesh><mesh>t3f{a}</mesh><mesh>t3g{a}</mesh></mesh>{/if}{@render children?.()}
