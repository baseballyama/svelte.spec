<script>
	let a = $state(0);
	let b = $state(9);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5, 6, 4, 1, 3]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 2, t: 'q' }, { id: 4, t: 'q' }, { id: 6, t: 'b' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 2; f = true; xs = [6, 5, 7, 8]; os = [{ id: 3, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 5, t: 'b' }; tag = 'div'; },
		() => { a = 5; b = 8; f = false; xs = [1]; os = [{ id: 3, t: 'cd' }]; o = null; },
		() => { a = 4; b = 6; f = true; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }]; },
		() => { o = { id: 1, t: 'q' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><span>v {xs.length > 4 ? 'big' : 'small'} / {a}</span><div>{a + 2 > 4} / {b * 2}</div></output>
<button onclick={() => steps[step++]()}>next</button>
