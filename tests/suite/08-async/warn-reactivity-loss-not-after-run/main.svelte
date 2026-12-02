<script>
	let x = $state(0);
	let y = $state(0);

	async function foo(value) {
		if (value) {
			await 1;
			await new Promise((r) => setTimeout(r, 10));
		}
		return value;
	}
</script>

<p>{x} {await foo(y)}</p>
<button onclick={() => (x += 1)}>x++</button>
<button onclick={() => (y += 1)}>y++</button>
