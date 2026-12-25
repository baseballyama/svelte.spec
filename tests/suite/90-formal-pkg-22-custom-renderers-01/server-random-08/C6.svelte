<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s6 " + a);
</script>
<div>t6a{a}</div>{#key a}<div>t6b{a}</div>{#if a < 4}<section>t6c{b}</section>{/if}{/key}<div>t6d{a}</div>{@render children?.()}
<style>
	:global(.x) { --mark: c6; }
</style>
