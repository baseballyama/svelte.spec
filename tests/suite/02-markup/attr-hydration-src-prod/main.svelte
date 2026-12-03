<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__attr_hydration_src_prod = (globalThis.__attr_hydration_src_prod ?? 0) + 1);
	const src = n === 1 ? 'https://example.com/server.png' : 'https://example.com/client.png';
</script>

<img {src} alt="" />
