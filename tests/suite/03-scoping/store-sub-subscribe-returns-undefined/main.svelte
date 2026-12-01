<script>
	const s = {
		subscribe(fn) {
			fn(1);
		}
	};
	let result;
	try {
		result = $s;
	} catch (e) {
		result = e.constructor.name;
	}
</script>

<p>{result}</p>
