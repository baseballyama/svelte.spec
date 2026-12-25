<script>
	import C3 from "./C3.svelte";
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:boundary><section>t2a{b}</section><svelte:boundary><section>t2b{b}</section><section>t2c{b}</section></svelte:boundary></svelte:boundary><section>t2d{a}</section>{#key a}<div><div>t2e{b}</div></div>{#if a < 4}<section>t2f{b}</section>{@html "<i>h2</i>"}{:else}<C4 a={2} b="p2" />{/if}{/key}{@render children?.()}<C3 a={1} />
<style>
	:global(.x) { --mark: c2; }
</style>
