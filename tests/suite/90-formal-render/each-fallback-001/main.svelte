<script>
	let a = $state(0);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 7; o = { id: 1, t: 'a' }; tag = 'svg'; },
		() => { a = 8; b = 4; xs = [5, 4]; os = [{ id: 3, t: 'b' }, { id: 6, t: 'b' }]; o = { id: 6, t: 'cd' }; tag = null; },
		() => { xs = [6]; tag = 'b'; },
		() => { a = 6; s = 'x y'; f = false; xs = [7, 6]; o = { id: 1, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
