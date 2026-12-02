<script>
	let a = $state(6);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2, 5, 3, 6, 1]);
	let os = $state([{ id: 3, t: 'a' }, { id: 2, t: 'q' }, { id: 1, t: 'q' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 8; b = 1; xs = [2]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'cd' }, { id: 6, t: 'x y' }]; },
		() => { b = 7; s = 'q'; xs = [7, 2, 8]; os = [{ id: 2, t: 'x y' }]; o = { id: 6, t: 'b' }; },
	];
	let step = 0;
</script>

<output><span class="" class:on={!f} class:big={b % 3 > 3}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
