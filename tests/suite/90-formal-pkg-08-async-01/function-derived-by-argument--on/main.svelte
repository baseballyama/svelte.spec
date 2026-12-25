<script>
	const p = Promise.resolve(1);
	async function g() {
		const x = $derived.by(await p);
		return () => x;
	}
	g;
</script>

<p>x</p>
