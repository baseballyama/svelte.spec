<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([1, 3, 5]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'a' }, { id: 1, t: 'x y' }, { id: 3, t: 'cd' }, { id: 5, t: 'a' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { b = 0; xs = [3, 5, 1]; os = [{ id: 5, t: 'a' }, { id: 6, t: 'q' }, { id: 2, t: 'a' }, { id: 1, t: 'x y' }, { id: 3, t: 'cd' }]; o = null; tag = 'section'; },
		() => { a = 6; xs = [1, 7, 3, 5]; os = [{ id: 6, t: 'q' }, { id: 5, t: 'a' }]; },
		() => { a = 2; b = 7; xs = [6, 2, 1, 4, 5]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'q' }]; o = { id: 4, t: 'a' }; },
		() => { s = 'q'; f = true; xs = [1, 7, 8, 4, 2, 5, 6]; os = [{ id: 9, t: 'b' }]; o = { id: 8, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
