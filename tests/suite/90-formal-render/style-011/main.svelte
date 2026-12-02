<script>
	let a = $state(4);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([3, 6, 4]);
	let os = $state([{ id: 4, t: 'q' }, { id: 2, t: 'q' }, { id: 3, t: 'x y' }, { id: 5, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 6; b = 3; s = 'b'; os = [{ id: 4, t: 'q' }, { id: 3, t: 'q' }, { id: 2, t: 'a' }]; tag = 'div'; },
		() => { b = 0; s = 'q'; os = [{ id: 6, t: 'cd' }, { id: 1, t: 'b' }, { id: 2, t: 'b' }, { id: 5, t: 'x y' }, { id: 4, t: 'q' }]; },
		() => { b = 3; xs = [4, 6, 3]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }, { id: 1, t: 'a' }, { id: 6, t: 'b' }, { id: 2, t: 'b' }]; },
		() => { s = 'x y'; xs = [4]; os = [{ id: 2, t: 'b' }, { id: 6, t: 'cd' }, { id: 3, t: 'cd' }, { id: 5, t: 'cd' }]; o = { id: 7, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div style:color|important={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
