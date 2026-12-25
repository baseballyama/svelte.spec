<script>
	let { a, b: [c = 1, ...r] } = $state.eager?.({ n: 1 });
</script>
