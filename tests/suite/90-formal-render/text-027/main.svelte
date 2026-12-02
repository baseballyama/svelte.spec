<script>
	let a = $state(1);
	let b = $state(5);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4]);
	let os = $state([{ id: 5, t: 'b' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 3; b = 1; xs = [3, 6, 4]; os = [{ id: 1, t: 'q' }, { id: 5, t: 'x y' }]; o = { id: 4, t: 'q' }; tag = 'span'; },
		() => { a = 9; xs = [1, 6, 2, 3]; os = [{ id: 1, t: 'a' }, { id: 4, t: 'q' }, { id: 3, t: 'b' }, { id: 5, t: 'b' }]; },
		() => { a = 6; b = 6; xs = [1, 2, 6, 7]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'n' }, { id: 1, t: 'a' }]; },
		() => { a = 4; f = false; xs = [7, 1, 6, 2]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'x y' }, { id: 5, t: 'q' }, { id: 3, t: 'x y' }]; o = { id: 3, t: 'q' }; tag = null; },
	];
	let step = 0;
</script>

<output><span>v {!f} / {b + 3}</span><div>v {!f}</div></output>
<button onclick={() => steps[step++]()}>next</button>
