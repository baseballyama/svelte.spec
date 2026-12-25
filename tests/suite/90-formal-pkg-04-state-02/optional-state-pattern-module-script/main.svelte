<script module>
	let { a, b: [c = 1, ...r] } = $state?.({ n: 1 });
</script>
