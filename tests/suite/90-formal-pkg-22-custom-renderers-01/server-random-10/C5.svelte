<script>
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
<svelte:head><meta name="m5" content={a} /></svelte:head><div>t5a{a}</div><C6 a={a} b="p5" /><section title={b}>{#if a < 2}<div>t5b{a}</div>{/if}</section>{@render children?.()}<C6 a={1} />
<style>
	:global(.x) { --mark: c5; }
</style>
