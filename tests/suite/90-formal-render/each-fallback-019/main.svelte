<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 6; b = 3; s = 'x y'; f = true; xs = [1]; os = [{ id: 1, t: 'b' }, { id: 5, t: 'b' }, { id: 4, t: 'cd' }, { id: 2, t: 'b' }, { id: 6, t: 'x y' }]; o = { id: 2, t: 'cd' }; tag = 'span'; },
		() => { s = 'cd'; xs = [5, 1]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }]; tag = 'b'; },
		() => { a = 0; xs = [7, 8, 5, 1]; os = [{ id: 1, t: 'b' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
