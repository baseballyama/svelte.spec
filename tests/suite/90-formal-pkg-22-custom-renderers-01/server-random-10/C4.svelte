<script>
	import C5 from "./C5.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s4 " + a);
</script>
<svelte:head><meta name="m4" content={a} /></svelte:head><div title={b}><C5 a={a} /><svelte:boundary><C5 a={a} b="p4" /></svelte:boundary></div>{@render children?.()}<C5 a={1} />
<style>
	:global(.x) { --mark: c4; }
</style>
