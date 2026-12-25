<svelte:options customRenderer={null} />
<script>
	import C2 from "./C2.svelte";
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
{#if a < 4}{#if a < 2}<C4 a={2} b="p1" /><div>t1a{a}</div>{:else}<div>t1b{b}</div>{/if}<C3 a={a} b="p1" />{/if}{#each [3] as x}{#if a < 3}<section>t1c{a}</section>{/if}{/each}<div>t1d{b}</div>{@render children?.()}<C2 a={1} />
