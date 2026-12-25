<svelte:options customRenderer={null} />
<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<div>{#if a < 1}<section>t4a{b}</section><div>t4b{b}</div>{/if}</div><svelte:boundary>{@html "<i>h4</i>"}</svelte:boundary>{@render children?.()}
<style>
	:global(.x) { --mark: c4; }
</style>
