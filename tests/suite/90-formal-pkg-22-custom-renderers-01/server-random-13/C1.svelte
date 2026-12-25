<svelte:options customRenderer={null} />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<svelte:head><meta name="m1" content={a} /></svelte:head>{#key a}<C4 a={3 + 4} b="p1" />{#if a < 2}<C4 a={a} b="p1" />{/if}{/key}<section><div title={b}><div>t1a{b}</div><C3 a={a} b="p1" /></div>{#each [3] as x}<C2 a={a} b="p1" />{/each}</section><C4 a={a} />{@render children?.()}<C2 a={1} />
