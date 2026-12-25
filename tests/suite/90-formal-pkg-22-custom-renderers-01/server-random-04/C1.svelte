<svelte:options customRenderer="./gl.js" />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
{#key a}{#each [] as x}<C5 a={a} /><box>t1a{x}</box>{:else}t1b{b}{/each}<C3 a={3 + 4} />{/key}<C3 a={a} />{@render children?.()}<C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
