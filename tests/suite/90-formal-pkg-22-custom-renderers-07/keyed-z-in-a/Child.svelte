<svelte:options customRenderer="./z.js" />
<script>
	let { i, s } = $props();
</script>
<c>{i}{s}</c>
