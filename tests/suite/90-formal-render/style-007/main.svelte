<script>
	let a = $state(6);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([3]);
	let os = $state([{ id: 3, t: 'q' }, { id: 1, t: 'a' }, { id: 2, t: 'cd' }, { id: 5, t: 'q' }, { id: 4, t: 'cd' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 2; s = 'a'; f = false; xs = [7, 8, 3]; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'cd' }, { id: 3, t: 'cd' }]; o = { id: 2, t: 'cd' }; tag = 'div'; },
		() => { a = 7; s = 'q'; f = true; os = [{ id: 4, t: 'q' }]; tag = 'b'; },
		() => { a = 3; b = 9; xs = [8, 3, 7]; os = [{ id: 4, t: 'x y' }]; },
		() => { a = 0; s = 'a'; xs = [7, 8]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
