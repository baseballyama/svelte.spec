<script>
	let a = $state(1);
	let b = $state(10);

	async function f() {
		a;
		await 1;
		return b;
	}
</script>

<button onclick={() => (a++, b++)}>+</button>
<p>{await f()}</p>
