<svelte:options customRenderer={null} />
<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<svelte:head><meta name="m4" content={a} /></svelte:head><div><C5 a={2}>{@html "<i>h4</i>"}<section>t4a{b}</section></C5><div title={a}>{@html "<i>h4</i>"}<C5 a={a} /></div></div>{#each [] as x}<section><div>t4b{a}</div>{@html "<i>h4</i>"}</section><svelte:boundary><section title={a}>t4c{a}</section></svelte:boundary>{/each}{@render children?.()}<C5 a={1} />
<style>
	:global(.x) { --mark: c4; }
</style>
