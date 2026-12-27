<svelte:options runes={true} customRenderer="./a.js" />
<script>
	let { v2 } = $props();
</script>
<b>{v2}</b>
