<script>
	import C3 from "./C3.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s2 " + a);
</script>
<svelte:head><meta name="m2" content={a} /></svelte:head><div>t2a{a}</div>{@html "<i>h2</i>"}{@render children?.()}<C3 a={1} />
