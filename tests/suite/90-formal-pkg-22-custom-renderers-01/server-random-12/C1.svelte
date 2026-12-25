<script>
	import C2 from "./C2.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<svelte:head><meta name="m1" content={a} /></svelte:head><C2 a={a}>{#each [] as x}{@html "<i>h1</i>"}{:else}t1a{a}{/each}<section><C2 a={a} b="p1" /></section></C2>{#if a < 4}<section title={a}>{@html "<i>h1</i>"}</section>{@html "<i>h1</i>"}{/if}{@render children?.()}<C2 a={1} />
