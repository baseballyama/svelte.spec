<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 5, t: 'a' }, { id: 2, t: 'a' }, { id: 4, t: 'q' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 1; os = [{ id: 3, t: 'b' }, { id: 1, t: 'b' }, { id: 4, t: 'b' }]; o = { id: 5, t: 'b' }; tag = 'b'; },
		() => { b = 9; f = false; os = [{ id: 3, t: 'a' }]; o = { id: 8, t: 'a' }; tag = 'div'; },
		() => { a = 2; s = 'a'; f = true; xs = [3, 2, 4, 6, 1]; os = [{ id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 6, t: 'b' }]; o = { id: 4, t: 'x y' }; tag = null; },
		() => { a = 9; b = 4; s = 'q'; f = false; xs = [3, 4, 6, 1, 2]; os = [{ id: 2, t: 'b' }]; o = { id: 8, t: 'a' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
