<script>
	let a = $state(2);
	let b = $state(2);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 3, 6]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 4, t: 'a' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { a = 1; b = 6; xs = [7, 4, 3, 6, 8]; os = [{ id: 6, t: 'cd' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }, { id: 4, t: 'b' }]; o = null; tag = 'section'; },
		() => { a = 7; s = 'x y'; xs = [3, 7, 4]; tag = 'div'; },
		() => { a = 5; b = 9; f = false; xs = [3, 4, 7, 8]; os = [{ id: 1, t: 'a' }, { id: 9, t: 'n' }, { id: 6, t: 'cd' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x}<span>{x}</span><i>{a}</i>{/each}</section><em>e</em>{s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
