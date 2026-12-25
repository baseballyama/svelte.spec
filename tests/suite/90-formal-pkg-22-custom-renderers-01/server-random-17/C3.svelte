<svelte:options customRenderer={null} />
<script>
	import C4 from "./C4.svelte";
	let { a = 0, b = "d", children } = $props();
	console.log("s3 " + a);
</script>
<svelte:head><meta name="m3" content={a} /></svelte:head><C4 a={2} b="p3" />{@render children?.()}<C4 a={1} />
