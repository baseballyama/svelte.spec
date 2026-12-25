<script>
	const p = Promise.resolve(1);
	const f = async () => {
		const x = $derived(await p);
		return () => x;
	};
	f();
</script>

<p>x</p>
