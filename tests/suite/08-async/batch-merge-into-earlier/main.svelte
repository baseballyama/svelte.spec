<script>
	let x = $state(0);
	let y = $state(0);
	let resolve;

	function q(value) {
		if (value === 0) return value;
		return new Promise((f) => (resolve = () => f(value)));
	}

	$effect(() => {
		console.log(`x ${x}`);
	});
</script>

<button onclick={() => { x = 1; y = 1; }}>first</button>
<button onclick={() => (x = 2)}>second</button>
<button onclick={() => resolve()}>resolve</button>

<p>{x} {y} {await q(y)}</p>
