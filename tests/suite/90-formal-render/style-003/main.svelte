<script>
	let a = $state(2);
	let b = $state(7);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 3]);
	let os = $state([{ id: 5, t: 'b' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { a = 7; b = 8; s = 'b'; xs = [4, 7]; os = [{ id: 5, t: 'b' }, { id: 6, t: 'cd' }]; o = { id: 4, t: 'q' }; tag = 'span'; },
		() => { b = 7; o = { id: 1, t: 'a' }; tag = null; },
		() => { a = 3; b = 6; s = 'cd'; xs = [4]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
