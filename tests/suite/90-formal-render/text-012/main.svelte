<script>
	let a = $state(1);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 2]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 1, t: 'a' }, { id: 3, t: 'q' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('section');
	const steps = [
		() => { a = 4; s = 'b'; os = [{ id: 9, t: 'n' }, { id: 1, t: 'a' }, { id: 4, t: 'x y' }]; o = { id: 5, t: 'a' }; tag = 'b'; },
		() => { a = 7; b = 6; f = true; os = [{ id: 4, t: 'a' }, { id: 1, t: 'a' }, { id: 9, t: 'n' }]; o = null; tag = 'div'; },
		() => { f = false; xs = [7, 5, 2]; o = { id: 7, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>n: {a * 2 > 4 ? 'big' : 'small'} / {f}</div></output>
<button onclick={() => steps[step++]()}>next</button>
