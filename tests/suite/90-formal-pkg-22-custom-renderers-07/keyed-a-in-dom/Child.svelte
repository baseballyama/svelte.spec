<svelte:options customRenderer="./a.js" />
<script>
	let { i, s } = $props();
</script>
<c>{i}{s}</c>
