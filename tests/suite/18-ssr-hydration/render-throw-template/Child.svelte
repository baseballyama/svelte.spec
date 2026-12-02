<script>
	let { value } = $props();
	function check(v) {
		if (v === 'error') throw globalThis.__ssr18_error;
		if (v === 'string') throw 'plain string';
		return v;
	}
</script>

<span>{check(value)}</span>
