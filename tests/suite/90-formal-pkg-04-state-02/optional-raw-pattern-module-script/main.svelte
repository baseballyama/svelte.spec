<script module>
	let { a, b: [c = 1, ...r] } = $state.raw?.({ n: 1 });
</script>
