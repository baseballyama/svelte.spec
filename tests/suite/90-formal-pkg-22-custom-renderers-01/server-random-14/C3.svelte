<svelte:options customRenderer="./gl.js" />
<script>
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
{#if a < 3}<box><C4 a={3 + 4} b="p3" /></box><mesh title={a}><C4 a={2} /></mesh>{:else}{#if a < 2}<mesh title={a}>t3a{a}</mesh>{/if}<box><C4 a={2} /></box>{/if}{@render children?.()}<C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
