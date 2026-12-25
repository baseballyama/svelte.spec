<script>
	const p = Promise.resolve(1);
	async function f() {
		return await p;
	}
	f();
</script>

<p>x</p>
