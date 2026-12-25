<script>
	let d = $derived(1);
	let { x = d, y = [d] } = $props();
	console.log(() => [x, y]);
</script>
