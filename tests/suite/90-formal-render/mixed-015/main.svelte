<script>
	let a = $state(2);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([3, 2, 4, 6, 5]);
	let os = $state([{ id: 5, t: 'q' }, { id: 1, t: 'x y' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 3; b = 0; xs = [6, 4, 2, 7, 3]; tag = 'span'; },
		() => { a = 6; s = 'cd'; f = false; xs = [7, 4, 6, 8]; os = [{ id: 5, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'x y' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><div><em>e</em>{b + 1 > 4 ? 'big' : 'small'}</div><section>{#each xs as x}<span>{x}</span><section>{#each xs as x (x)}<span>{x}</span>{s}{/each}</section>{/each}</section></div></output>
<button onclick={() => steps[step++]()}>next</button>
