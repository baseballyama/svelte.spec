<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 3, 2, 4, 5]);
	let os = $state([{ id: 4, t: 'b' }, { id: 1, t: 'cd' }, { id: 3, t: 'b' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { b = 0; s = 'a'; f = true; xs = [7, 6]; os = [{ id: 1, t: 'x y' }, { id: 4, t: 'b' }]; },
		() => { a = 9; b = 4; xs = [5, 3]; os = [{ id: 1, t: 'q' }, { id: 4, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><span>{a % 3 > 4 ? 'big' : 'small'} / {a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
