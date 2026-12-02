<script>
	let a = $state(7);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'a' }, { id: 6, t: 'b' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 0; b = 8; f = false; xs = [3, 4]; o = { id: 4, t: 'x y' }; },
		() => { s = 'x y'; os = [{ id: 2, t: 'a' }]; o = null; },
		() => { f = true; xs = [1, 4]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'a' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><span class={{ p: f, q: !f, r: b > 3 }}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
