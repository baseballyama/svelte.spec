<script>
	let a = $state(5);
	let b = $state(4);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'b' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 1, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 4; s = 'cd'; xs = [5, 4]; },
		() => { a = 7; b = 7; s = 'a'; xs = [4, 5, 7]; o = null; tag = null; },
		() => { a = 8; xs = [4, 5]; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }]; },
		() => { a = 0; b = 0; s = 'q'; f = true; xs = [5, 7, 4]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{@html a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
