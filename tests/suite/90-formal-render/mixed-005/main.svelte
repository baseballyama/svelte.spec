<script>
	let a = $state(9);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 5]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 4; b = 6; s = 'b'; xs = [2]; os = [{ id: 2, t: 'cd' }, { id: 4, t: 'b' }, { id: 1, t: 'q' }]; o = { id: 5, t: 'a' }; tag = 'svg'; },
		() => { f = true; xs = [7, 2]; os = [{ id: 4, t: 'a' }, { id: 2, t: 'cd' }, { id: 1, t: 'x y' }, { id: 3, t: 'x y' }, { id: 6, t: 'cd' }]; },
		() => { b = 5; s = 'x y'; xs = [2, 3]; os = [{ id: 2, t: 'cd' }, { id: 4, t: 'q' }]; o = { id: 7, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>x{a % 3}y z{'z'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
