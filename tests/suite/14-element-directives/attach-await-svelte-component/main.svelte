<script>
	import Child from "./Child.svelte";
	const p = Promise.resolve(() => {});
</script>

<svelte:component this={Child} {@attach await p} />
