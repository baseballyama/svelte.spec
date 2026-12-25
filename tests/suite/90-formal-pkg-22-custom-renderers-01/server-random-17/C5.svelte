<svelte:options customRenderer={null} />
<script>
	import C6 from "./C6.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
<svelte:head><meta name="m5" content={a} /></svelte:head>{#key a}<section>t5a{b}</section><section>{@html "<i>h5</i>"}</section>{/key}{@render children?.()}<C6 a={1} />
<style>
	:global(.x) { --mark: c5; }
</style>
