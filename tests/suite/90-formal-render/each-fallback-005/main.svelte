<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([4, 5, 6, 2]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 2, t: 'a' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { xs = [5, 7, 4, 6]; os = [{ id: 1, t: 'x y' }, { id: 2, t: 'a' }]; },
		() => { a = 4; b = 8; s = 'x y'; xs = [4, 5, 7]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }, { id: 1, t: 'cd' }]; },
		() => { b = 5; s = 'cd'; f = true; xs = []; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
