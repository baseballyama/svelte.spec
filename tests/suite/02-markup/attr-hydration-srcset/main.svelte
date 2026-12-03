<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__attr_hydration_srcset = (globalThis.__attr_hydration_srcset ?? 0) + 1);
	// the candidates differ only after their first characters
	const srcset = n === 1 ? 'x.png 1x, y.png 2x' : 'x.jpg 1x, y.png 2x';
</script>

<img {srcset} alt="" />
