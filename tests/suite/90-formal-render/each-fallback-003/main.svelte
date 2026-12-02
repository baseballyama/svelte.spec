<script>
	let a = $state(4);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 3, 2, 4, 5]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 5, t: 'b' }, { id: 6, t: 'x y' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { a = 9; s = 'b'; xs = [8, 3, 5, 7, 6, 4, 2]; os = [{ id: 6, t: 'x y' }, { id: 3, t: 'a' }, { id: 5, t: 'b' }]; o = { id: 1, t: 'x y' }; tag = 'span'; },
		() => { b = 1; xs = [3, 8, 5]; os = [{ id: 5, t: 'b' }, { id: 3, t: 'b' }, { id: 6, t: 'x y' }]; o = null; },
		() => { b = 3; xs = []; os = [{ id: 6, t: 'a' }, { id: 3, t: 'x y' }, { id: 5, t: 'b' }]; o = { id: 7, t: 'x y' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : []}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
