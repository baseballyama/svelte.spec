<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__attr_hydration_src_same_url = (globalThis.__attr_hydration_src_same_url ?? 0) + 1);
	// the document base URL of the conformance environment is http://localhost/
	const src = n === 1 ? 'http://localhost/a.png' : '/a.png';
	const srcset = n === 1 ? 'a.png 1x,   b.png 2x' : 'a.png 1x, b.png 2x';
</script>

<img {src} alt="" />
<img {srcset} alt="" />
