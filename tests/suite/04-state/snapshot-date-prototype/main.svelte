<script>
	const fake = Object.assign(Object.create(Date.prototype), { toJSON: () => ({ a: 1 }) });
	let result;

	try {
		result = JSON.stringify($state.snapshot(fake));
	} catch (e) {
		result = e.name;
	}
</script>

<p>{result}</p>
