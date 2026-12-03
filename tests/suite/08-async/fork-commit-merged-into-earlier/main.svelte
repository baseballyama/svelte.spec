<script>
	import { fork } from 'svelte';

	let x = $state(0);
	let z = $state(0);
	let f;
	const pending = new Map();

	function load(name, value) {
		if (value === 0) return `${name}${value}`;
		return new Promise((resolve) => pending.set(`${name}${value}`, () => resolve(`${name}${value}`)));
	}

	function commit() {
		f.commit().then(() => console.log(`committed ${document.querySelector('p').textContent}`));
		console.log(`returned ${document.querySelector('p').textContent}`);
	}
</script>

<button onclick={() => { x = 1; z = 1; }}>update</button>
<button onclick={() => (f = fork(() => (x = 5)))}>fork</button>
<button onclick={() => pending.get('f5')()}>f5</button>
<button onclick={commit}>commit</button>
<button onclick={() => pending.get('f1')()}>f1</button>
<button onclick={() => pending.get('g1')()}>g1</button>

<p>{x} {z} {await load('f', x)} {await load('g', z)}</p>
