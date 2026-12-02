<script>
	let a = $state(1);
	let b = $state(1);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'a' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('section');
	const steps = [
		() => { a = 9; b = 8; s = 'q'; o = null; tag = 'b'; },
		() => { a = 2; xs = [5, 1]; os = [{ id: 1, t: 'x y' }, { id: 2, t: 'cd' }]; },
		() => { b = 7; xs = [1, 5]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'b' }, { id: 1, t: 'x y' }]; o = { id: 6, t: 'x y' }; tag = null; },
	];
	let step = 0;
</script>

<output><span class:on={xs.length % 2 === 0}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
