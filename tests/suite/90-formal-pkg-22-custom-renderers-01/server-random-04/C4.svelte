<svelte:options customRenderer="./gl.js" />
<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
{#if a < 3}<box title={a}><C5 a={a} /><box>t4a{b}</box></box>{/if}{@render children?.()}<C5 a={1} />
