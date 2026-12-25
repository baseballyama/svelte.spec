<svelte:options customRenderer={null} />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<svelte:head><meta name="m1" content={a} /></svelte:head>{#if a < 2}<div><section>t1a{b}</section>{@html "<i>h1</i>"}</div><C2 a={3 + 4} />{:else}{#each [] as x}<C4 a={3 + 4} b="p1" />{/each}{/if}{#each [1, 2] as x}{#if a < 4}<C3 a={a} b="p1" />{/if}{:else}t1b{a}{/each}<section>t1c{b}</section>{@render children?.()}<C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
