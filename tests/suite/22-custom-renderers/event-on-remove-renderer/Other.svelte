<svelte:options customRenderer="./other.js" />
<script>
	let { offs } = $props();
	$effect(() => offs[0]());
</script>
<other></other>
