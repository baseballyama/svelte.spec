<svelte:options customRenderer="./gl.js" />
<script>
	import C4 from "./C4.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
{#if a < 1}<svelte:boundary><C5 a={3 + 4} b="p3" /></svelte:boundary><box><C4 a={3 + 4} b="p3" /><C4 a={3 + 4} b="p3" /></box>{:else}{#key a}<C4 a={2} b="p3" /><box>t3a{a}</box>{/key}{#if a < 1}<C4 a={2} b="p3" /><mesh>t3b{a}</mesh>{/if}{/if}<mesh title={a}><C5 a={3 + 4}><C5 a={3 + 4} /></C5>{#key a}<C5 a={2} /><C5 a={a} />{/key}</mesh>{#if a < 2}<box>t3c{b}</box><svelte:boundary><C5 a={3 + 4} /><C5 a={3 + 4} /></svelte:boundary>{/if}{@render children?.()}<C4 a={1} />
<style>
	:global(.x) { --mark: c3; }
</style>
