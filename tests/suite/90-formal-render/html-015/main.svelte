<script>
	let a = $state(8);
	let b = $state(2);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6, 4, 5, 2, 3]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { s = 'b'; xs = [3, 6, 7, 8, 2, 4, 5]; tag = 'section'; },
		() => { a = 7; os = [{ id: 3, t: 'q' }, { id: 6, t: 'cd' }, { id: 5, t: 'cd' }]; },
		() => { b = 9; s = 'q'; f = false; os = []; o = { id: 2, t: 'q' }; },
		() => { a = 3; b = 2; s = 'cd'; xs = [7, 6, 3, 8]; o = null; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{@html a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
