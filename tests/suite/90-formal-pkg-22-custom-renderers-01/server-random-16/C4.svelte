<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<section><svelte:boundary><section title={a}>t4a{a}</section></svelte:boundary></section>{#if a < 4}{@html "<i>h4</i>"}{#if a < 3}<div>t4b{a}</div>{/if}{/if}{#key a}<div>t4c{a}</div><svelte:boundary><section>t4d{b}</section><div>t4e{b}</div></svelte:boundary>{/key}
<style>
	:global(.x) { --mark: c4; }
</style>
