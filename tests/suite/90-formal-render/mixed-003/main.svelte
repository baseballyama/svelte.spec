<script>
	let a = $state(5);
	let b = $state(6);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 6]);
	let os = $state([{ id: 3, t: 'cd' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('section');
	const steps = [
		() => { a = 7; b = 2; s = 'cd'; xs = [8, 2, 7, 6]; os = [{ id: 5, t: 'x y' }, { id: 3, t: 'a' }, { id: 2, t: 'x y' }, { id: 6, t: 'q' }, { id: 4, t: 'q' }]; tag = 'svg'; },
		() => { s = 'q'; f = true; xs = [7, 8]; os = [{ id: 2, t: 'x y' }, { id: 3, t: 'a' }, { id: 5, t: 'cd' }, { id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x}<span>{x}</span>y z{a % 3}{/each}</section>{s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
