<script>
	let a = $state(3);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([5, 2, 1, 6]);
	let os = $state([{ id: 2, t: 'b' }, { id: 3, t: 'b' }, { id: 4, t: 'cd' }, { id: 6, t: 'b' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { b = 9; s = 'a'; xs = [5]; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'q' }, { id: 5, t: 'cd' }, { id: 2, t: 'x y' }]; tag = 'span'; },
		() => { a = 6; b = 8; os = [{ id: 4, t: 'cd' }, { id: 5, t: 'x y' }, { id: 6, t: 'q' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{@html f ? null : s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
