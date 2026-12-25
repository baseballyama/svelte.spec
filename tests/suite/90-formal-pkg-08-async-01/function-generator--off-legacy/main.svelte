<script>
	const p = Promise.resolve(1);
	async function* f() {
		yield await p;
	}
	f();
</script>

<p>x</p>
