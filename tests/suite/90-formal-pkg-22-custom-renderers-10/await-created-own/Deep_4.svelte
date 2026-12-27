<svelte:options runes={true} customRenderer="./a.js" />
<script>
	let { v1 } = $props();
</script>
<u>{v1}</u>
