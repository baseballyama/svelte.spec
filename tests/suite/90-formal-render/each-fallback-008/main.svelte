<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 4, t: 'q' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { a = 3; b = 0; s = 'q'; xs = []; os = [{ id: 1, t: 'x y' }]; o = null; },
		() => { a = 0; b = 7; xs = [1, 6, 4]; os = [{ id: 4, t: 'b' }, { id: 3, t: 'q' }]; },
		() => { a = 1; b = 9; xs = [5, 6, 3, 2]; os = []; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
