<script>
	let x = $state(0);
	let z = $state(0);
	const pending = new Map();

	function load(name, value) {
		if (value === 0) return `${name}${value}`;
		return new Promise((resolve) => pending.set(`${name}${value}`, () => resolve(`${name}${value}`)));
	}
</script>

<button onclick={() => { x = 1; z = 1; }}>first</button>
<button onclick={() => (x = 2)}>second</button>
<button onclick={() => pending.get('f2')()}>f2</button>
<button onclick={() => pending.get('g1')()}>g1</button>
<button onclick={() => pending.get('f1')()}>f1</button>

<p>{x} {z} {await load('f', x)} {await load('g', z)}</p>
