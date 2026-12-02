<script>
	let a = $state(6);
	let b = $state(1);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 2]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { b = 6; xs = [2, 7, 6]; os = [{ id: 6, t: 'b' }, { id: 9, t: 'n' }, { id: 1, t: 'q' }]; o = { id: 4, t: 'x y' }; tag = 'span'; },
		() => { s = 'cd'; f = true; xs = [7, 6, 2]; os = [{ id: 1, t: 'x y' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'a' }; tag = 'b'; },
		() => { a = 2; b = 0; xs = [5]; os = []; },
		() => { a = 0; s = 'q'; xs = [5, 7]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
