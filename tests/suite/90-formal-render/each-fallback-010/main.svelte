<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4]);
	let os = $state([{ id: 1, t: 'q' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 1, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { a = 1; b = 2; xs = []; os = [{ id: 9, t: 'n' }, { id: 1, t: 'q' }, { id: 5, t: 'x y' }]; tag = null; },
		() => { a = 2; xs = [4]; os = [{ id: 5, t: 'b' }, { id: 1, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : [] as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
