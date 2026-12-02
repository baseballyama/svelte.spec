<script>
	let a = $state(1);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 2, 5]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 3, t: 'x y' }, { id: 2, t: 'a' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 8; b = 3; xs = []; os = [{ id: 2, t: 'b' }, { id: 3, t: 'q' }, { id: 5, t: 'cd' }]; },
		() => { a = 7; b = 5; s = 'b'; os = []; o = { id: 3, t: 'a' }; },
		() => { a = 0; b = 7; s = 'cd'; o = null; },
		() => { a = 9; xs = [5, 3, 2, 1]; o = { id: 2, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
