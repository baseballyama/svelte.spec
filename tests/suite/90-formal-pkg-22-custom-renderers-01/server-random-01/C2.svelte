<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:head><meta name="m2" content={a} /></svelte:head><div><div><C3 a={3 + 4} /><C3 a={a} b="p2" /></div></div>{#key a}{#key a}<section>t2a{a}</section>{/key}{#key a}<section>t2b{b}</section>{@html "<i>h2</i>"}{/key}{/key}<div><svelte:boundary><C3 a={a} /></svelte:boundary></div>{@render children?.()}<C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
