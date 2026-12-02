<script>
	let a = $state(6);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([2, 5, 1, 3]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { b = 9; f = false; xs = [3, 1, 5, 2, 7]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'b'; },
		() => { a = 2; s = 'a'; xs = []; os = [{ id: 1, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'x y' }; },
		() => { s = 'x y'; xs = [7, 3, 2]; os = [{ id: 1, t: 'a' }]; },
		() => { a = 1; s = 'a'; os = [{ id: 4, t: 'x y' }, { id: 1, t: 'x y' }, { id: 3, t: 'cd' }, { id: 6, t: 'x y' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#each xs as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
