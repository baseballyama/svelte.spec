<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<svelte:head><meta name="m4" content={a} /></svelte:head>{#if a < 3}<section><div>t4a{b}</div></section>{/if}{#key a}<section><section>t4b{b}</section><div>t4c{b}</div></section>{/key}{@render children?.()}
<style>
	:global(.x) { --mark: c4; }
</style>
