<script>
	const data = JSON.parse('{"__proto__":{"injected":true},"ordinary":42}');
	const copy = $state.snapshot(data);
	const nested = $state.snapshot([data])[0];

	function describe(value) {
		return [
			Object.keys(value).join(),
			Object.getPrototypeOf(value) === Object.prototype,
			'injected' in value,
			value.ordinary
		].join(' ');
	}
</script>

<p>{describe(copy)}</p>
<p>{describe(nested)}</p>
