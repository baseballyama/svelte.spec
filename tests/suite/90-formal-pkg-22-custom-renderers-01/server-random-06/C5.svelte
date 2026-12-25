<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
{#if a < 4}<section>t5a{b}</section><svelte:boundary>{@html "<i>h5</i>"}<div>t5b{b}</div></svelte:boundary>{:else}<svelte:boundary><section>t5c{a}</section></svelte:boundary>{@html "<i>h5</i>"}{/if}{#key a}<section>t5d{a}</section>{/key}{@render children?.()}
<style>
	:global(.x) { --mark: c5; }
</style>
