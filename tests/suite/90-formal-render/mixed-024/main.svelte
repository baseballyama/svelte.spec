<script>
	let a = $state(6);
	let b = $state(0);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([4, 6, 5, 2, 3]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { s = 'cd'; xs = [2, 7, 3, 4, 6, 5, 8]; o = { id: 4, t: 'cd' }; tag = 'svg'; },
		() => { b = 2; s = 'q'; xs = [3, 4, 2, 7]; os = [{ id: 6, t: 'cd' }, { id: 1, t: 'a' }, { id: 3, t: 'q' }, { id: 4, t: 'x y' }, { id: 5, t: 'cd' }]; o = { id: 8, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><b>{!f}</b><div data-s={b > 4 ? 'big' : 'small'}>y z{b}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
