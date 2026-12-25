<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<svelte:head><meta name="m4" content={a} /></svelte:head><svelte:boundary><svelte:boundary><section title={a}>t4a{b}</section><div>t4b{a}</div></svelte:boundary><div>t4c{a}</div></svelte:boundary>{@html "<i>h4</i>"}{#if a < 3}{#if a < 4}<div title={b}>t4d{b}</div><div>t4e{b}</div>{:else}<div>t4f{a}</div><section>t4g{a}</section>{/if}{:else}{@html "<i>h4</i>"}{/if}{@render children?.()}
