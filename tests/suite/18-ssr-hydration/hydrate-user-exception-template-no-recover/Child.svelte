<script>
	function boom(v) {
		if (globalThis.__ssr18_fail > 0) {
			globalThis.__ssr18_fail--;
			throw (globalThis.__ssr18_error = new Error('template boom'));
		}
		return v;
	}
</script>

<span>{boom('child')}</span>
