<script>
	let a = $state(4);
	let b = $state(4);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([4, 3, 2, 6]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 3, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { xs = [3, 2]; },
		() => { a = 9; b = 0; o = { id: 4, t: 'b' }; tag = 'span'; },
		() => { a = 3; b = 5; xs = [2, 7, 3]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'x y' }, { id: 5, t: 'x y' }]; o = null; tag = 'section'; },
	];
	let step = 0;
</script>

<output><span class="">{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
