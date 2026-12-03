<script>
	function boom() {
		globalThis.__ssr18_boom = new Error('template boom');
		throw globalThis.__ssr18_boom;
	}
</script>

<span>{boom()}</span>
