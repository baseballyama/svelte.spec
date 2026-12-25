<script>
	import C2 from "./C2.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s1 " + a);
</script>
<div>t1a{a}</div><C2 a={3 + 4}><svelte:boundary><section>t1b{a}</section></svelte:boundary></C2>{#each [1, 2] as x}<svelte:boundary>{@html "<i>h1</i>"}<section>t1c{x}</section></svelte:boundary><C4 a={a} b="p1"><div title={a}>t1d{b}</div>{@html "<i>h1</i>"}</C4>{:else}t1e{b}{/each}{@render children?.()}<C2 a={1} />
<style>
	:global(.x) { --mark: c1; }
</style>
