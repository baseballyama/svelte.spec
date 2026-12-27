<svelte:options runes={true} customRenderer="./a.js" />
<script>
	let { v1 } = $props();
</script>
<i>{v1}</i>
