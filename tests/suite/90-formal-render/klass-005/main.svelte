<script>
	let a = $state(9);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 6, 4]);
	let os = $state([{ id: 3, t: 'x y' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 6; b = 2; xs = [8, 4, 7, 5, 6]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; tag = null; },
		() => { s = 'a'; f = false; xs = [8, 7]; tag = 'span'; },
		() => { a = 8; os = [{ id: 9, t: 'x y' }]; o = { id: 2, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><span class class:z={b % 3 % 2 === 0} class:p={!f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
