<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 2]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 4, t: 'b' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 2; b = 5; f = false; xs = [8, 7, 2, 5]; },
		() => { a = 4; b = 9; s = 'b'; xs = [8, 7, 5, 2]; os = [{ id: 6, t: 'x y' }]; },
		() => { b = 3; s = 'x y'; xs = []; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 7, t: 'cd' }; },
		() => { a = 9; s = 'a'; f = true; xs = [2, 8]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'b' }]; o = { id: 2, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
