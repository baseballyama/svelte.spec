<script>
	let n = $state(0);
	let other = $state(0);
	const pending = new Map();

	function q(value) {
		console.log(`q(${value})`);
		if (value === 0) return value;
		return new Promise((resolve) => pending.set(value, () => resolve(value)));
	}
</script>

<button onclick={() => { n = 1; other = 1; }}>first</button>
<button onclick={() => (n = 2)}>second</button>
<button onclick={() => pending.get(3)()}>q(3)</button>
<button onclick={() => pending.get(2)()}>q(2)</button>

<p>{n} {other} {await q(n + other)}</p>
