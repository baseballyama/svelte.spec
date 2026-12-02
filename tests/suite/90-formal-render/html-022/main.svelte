<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 3]);
	let os = $state([{ id: 3, t: 'b' }, { id: 4, t: 'cd' }, { id: 5, t: 'q' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { a = 8; b = 9; xs = [6, 7, 8, 3]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }, { id: 5, t: 'q' }, { id: 3, t: 'q' }]; o = { id: 2, t: 'q' }; },
		() => { a = 6; s = 'x y'; xs = [8, 7, 6]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }]; },
		() => { os = [{ id: 9, t: 'q' }]; o = { id: 1, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>[{@html s + ' & ' + a}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
