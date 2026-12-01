<script>
	function slow(value, ms) {
		console.log(`start ${value}`);
		return new Promise((f) =>
			setTimeout(() => {
				console.log(`end ${value}`);
				f(value);
			}, ms)
		);
	}
</script>

<p>{await slow('a', 30)}</p>
<p>{await slow('b', 1)}</p>
