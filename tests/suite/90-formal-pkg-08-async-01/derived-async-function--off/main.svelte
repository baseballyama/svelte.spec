<script>
	const p = Promise.resolve(1);
	async function f() {
		const x = $derived(await p);
		return () => x;
	}
	f();
</script>

<p>x</p>
