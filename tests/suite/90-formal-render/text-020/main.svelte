<script>
	let a = $state(8);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 1]);
	let os = $state([{ id: 5, t: 'a' }, { id: 6, t: 'b' }, { id: 4, t: 'b' }, { id: 2, t: 'x y' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 3, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { os = [{ id: 2, t: 'x y' }, { id: 1, t: 'q' }, { id: 6, t: 'b' }, { id: 4, t: 'b' }, { id: 5, t: 'b' }]; o = { id: 1, t: 'cd' }; tag = 'div'; },
		() => { a = 5; xs = [2]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }, { id: 2, t: 'x y' }, { id: 6, t: 'q' }]; o = { id: 6, t: 'a' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{'m n'} / {b % 3}</div><div>n: {a * 2 > 3} / {a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
