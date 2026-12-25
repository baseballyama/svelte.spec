<svelte:options customRenderer="./gl.js" />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<mesh title={a}><box title={b}><C2 a={a} b="p1" /></box><mesh>t1a{a}</mesh></mesh><mesh title={a}><mesh><C2 a={2} /><C3 a={a} b="p1" /></mesh>{#key a}<box>t1b{a}</box>{/key}</mesh><box title={b}>{#each [1, 2] as x}<C2 a={2} />{:else}t1c{b}{/each}{#each [3] as x}<C2 a={a} b="p1" /><C2 a={3 + 4} b="p1" />{:else}t1d{b}{/each}</box>{@render children?.()}<C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
