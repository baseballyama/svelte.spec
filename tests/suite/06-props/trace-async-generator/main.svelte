<script>
	async function* gen() {
		$inspect.trace();
		yield 1;
	}
</script>
