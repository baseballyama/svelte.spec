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

<button onclick={() => (n = 1)}>first</button>
<button onclick={() => (other = 5)}>second</button>
<button onclick={() => pending.get(5)()}>q(5)</button>
<button onclick={() => pending.get(1)()}>q(1)</button>
<button onclick={() => pending.get(6)()}>q(6)</button>

<p>{n} {other} {await q(n + other)}</p>
