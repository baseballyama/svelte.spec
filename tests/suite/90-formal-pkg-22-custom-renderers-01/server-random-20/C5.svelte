<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
{#key a}{#if a < 1}{@html "<i>h5</i>"}{:else}<section>t5a{a}</section>{/if}{#key a}<div>t5b{a}</div>{/key}{/key}{#each [1, 2] as x}{#if a < 4}<section>t5c{x}</section>{@html "<i>h5</i>"}{:else}<div>t5d{b}</div><section>t5e{a}</section>{/if}{:else}t5f{b}{/each}
<style>
	:global(.x) { --mark: c5; }
</style>
