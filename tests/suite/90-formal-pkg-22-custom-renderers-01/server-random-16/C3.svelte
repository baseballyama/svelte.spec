<svelte:options customRenderer="./gl.js" />
<script>
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<box><mesh>t3a{b}</mesh></box><mesh title={a}><C4 a={a}><C4 a={a} b="p3" /><C4 a={3 + 4} /></C4><C4 a={2}><box>t3b{a}</box><box>t3c{a}</box></C4></mesh>{@render children?.()}<C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
