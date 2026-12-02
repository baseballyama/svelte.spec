<script>
	let a = $state(4);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 6, t: 'cd' }, { id: 3, t: 'q' }, { id: 5, t: 'cd' }, { id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { b = 0; xs = [8, 6, 7]; os = [{ id: 4, t: 'a' }, { id: 5, t: 'cd' }, { id: 3, t: 'q' }, { id: 6, t: 'cd' }]; o = { id: 8, t: 'b' }; tag = 'svg'; },
		() => { a = 2; b = 3; xs = [1, 2, 4, 6]; os = []; tag = null; },
		() => { xs = [2, 1, 4]; o = { id: 1, t: 'a' }; tag = 'b'; },
		() => { s = 'x y'; f = false; xs = [2]; os = [{ id: 4, t: 'a' }, { id: 6, t: 'cd' }, { id: 5, t: 'x y' }, { id: 1, t: 'a' }, { id: 2, t: 'q' }]; o = null; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#if b % 3 % 2 === 0}<em>e</em>{a % 3}{:else if xs.length}<i>{a + 1}</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
