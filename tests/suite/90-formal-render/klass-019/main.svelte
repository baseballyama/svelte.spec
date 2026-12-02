<script>
	let a = $state(3);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([5, 3, 6, 4, 2]);
	let os = $state([{ id: 5, t: 'b' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { b = 7; xs = [6, 3, 5, 4]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'b' }]; o = { id: 1, t: 'a' }; tag = 'b'; },
		() => { a = 4; b = 1; xs = [6, 7]; os = [{ id: 5, t: 'b' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 2; b = 8; f = true; os = [{ id: 9, t: 'n' }, { id: 5, t: 'q' }]; },
		() => { b = 3; s = 'x y'; xs = [2, 1, 6, 4]; os = [{ id: 9, t: 'n' }]; o = { id: 2, t: 'q' }; },
	];
	let step = 0;
</script>

<output><span class:on={b > 4}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
