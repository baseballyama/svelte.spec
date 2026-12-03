<script>
	let a = $state(1);
	let b = $state(2);
	let c = $state(3);

	async function sum() {
		const x = await Promise.resolve(0);
		return x + a + b + c;
	}
</script>

<button onclick={() => { a++; b++; c++; }}>increment</button>
<p>{await sum()}</p>
