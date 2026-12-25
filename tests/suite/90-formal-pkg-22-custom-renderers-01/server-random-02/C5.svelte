<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
<svelte:head><meta name="m5" content={a} /></svelte:head>{#key a}<div><section>t5a{b}</section></div>{/key}{@html "<i>h5</i>"}<svelte:boundary>{#if a < 2}<section>t5b{a}</section>{:else}<div>t5c{b}</div>{/if}{#if a < 3}{@html "<i>h5</i>"}{@html "<i>h5</i>"}{:else}<div>t5d{a}</div><section>t5e{a}</section>{/if}</svelte:boundary>
<style>
	:global(.x) { --mark: c5; }
</style>
