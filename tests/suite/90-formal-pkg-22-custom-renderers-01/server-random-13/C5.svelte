<script>
	let { a = 0, b = "d", children } = $props();
	console.log("s5 " + a);
</script>
<svelte:head><meta name="m5" content={a} /></svelte:head><div>t5a{b}</div><div>t5b{b}</div>{@render children?.()}
