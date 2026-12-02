<script>
	let a = $state(3);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([{ id: 2, t: 'a' }, { id: 5, t: 'q' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { b = 0; s = 'a'; os = [{ id: 4, t: 'b' }, { id: 6, t: 'q' }, { id: 2, t: 'cd' }, { id: 3, t: 'b' }, { id: 1, t: 'cd' }]; tag = 'span'; },
		() => { a = 5; b = 9; s = 'cd'; xs = [7, 1]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'cd' }]; o = null; },
		() => { a = 3; b = 5; xs = [1, 7]; os = [{ id: 3, t: 'cd' }, { id: 4, t: 'cd' }]; o = { id: 1, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
