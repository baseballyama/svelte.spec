<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
{#key a}{@html "<i>h5</i>"}{/key}<div><svelte:boundary><div>t5a{b}</div></svelte:boundary></div><div>t5b{b}</div>
<style>
	:global(.x) { --mark: c5; }
</style>
