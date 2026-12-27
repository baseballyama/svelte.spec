<script>
	const a = [1, 2];
	Object.defineProperty(a, 0, {
		get() {
			throw new Error('getter');
		}
	});
	console.log(a.includes(3, 1));
</script>
