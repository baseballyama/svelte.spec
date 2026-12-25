<svelte:options customRenderer="./gl.js" />
<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
{#each [1, 2] as x}<svelte:boundary><C3 a={a} /><mesh>t2a{b}</mesh></svelte:boundary><svelte:boundary><C3 a={2} b="p2" /></svelte:boundary>{:else}t2b{a}{/each}<C3 a={a} b="p2" /><mesh title={a}><svelte:boundary><C3 a={a} /></svelte:boundary></mesh>{@render children?.()}<C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
