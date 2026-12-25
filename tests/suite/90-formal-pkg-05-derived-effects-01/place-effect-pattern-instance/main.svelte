<script>
	let { a, b: [c = 1, ...r] } = $effect(() => {});
</script>
