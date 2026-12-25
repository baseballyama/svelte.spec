<svelte:options customRenderer={null} />
<script>
	import C2 from "./C2.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<svelte:head><meta name="m1" content={a} /></svelte:head>{#if a < 4}<div>t1a{b}</div>{#key a}<section>t1b{a}</section><div>t1c{a}</div>{/key}{:else}{#each [3] as x}<div>t1d{a}</div>{:else}t1e{a}{/each}{/if}<section title={b}><section title={b}><C2 a={a} /></section>{@html "<i>h1</i>"}</section>{@render children?.()}<C2 a={1} />
