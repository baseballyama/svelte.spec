<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 5, 4, 3, 1]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 1, t: 'b' }, { id: 3, t: 'a' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { b = 9; s = 'cd'; xs = [6, 3, 5, 4]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }, { id: 5, t: 'x y' }, { id: 4, t: 'x y' }, { id: 1, t: 'b' }]; tag = 'section'; },
		() => { a = 3; b = 6; f = true; xs = [6, 7]; os = [{ id: 5, t: 'cd' }, { id: 9, t: 'a' }, { id: 3, t: 'b' }]; o = null; tag = null; },
		() => { a = 7; b = 5; s = 'a'; f = false; xs = [6]; os = [{ id: 3, t: 'cd' }]; o = { id: 3, t: 'x y' }; },
		() => { b = 7; s = 'b'; os = [{ id: 3, t: 'q' }]; o = { id: 4, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><span class class:on={f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
