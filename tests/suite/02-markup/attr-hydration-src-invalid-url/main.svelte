<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__attr_hydration_src_invalid_url = (globalThis.__attr_hydration_src_invalid_url ?? 0) + 1);
	const src = n === 1 ? 'a.png' : 'http://[';
</script>

<img {src} alt="" />
