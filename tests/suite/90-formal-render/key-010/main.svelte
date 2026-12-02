<script>
	let a = $state(3);
	let b = $state(8);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([2, 1]);
	let os = $state([{ id: 1, t: 'q' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { b = 4; xs = [1, 2]; os = [{ id: 2, t: 'b' }, { id: 5, t: 'x y' }, { id: 1, t: 'cd' }, { id: 6, t: 'cd' }]; tag = 'section'; },
		() => { s = 'q'; xs = [3, 4, 1, 6]; os = [{ id: 2, t: 'b' }]; o = { id: 2, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div>{#key s}{f}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
