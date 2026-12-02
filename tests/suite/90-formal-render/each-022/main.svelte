<script>
	let a = $state(5);
	let b = $state(5);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([4, 3, 1, 5]);
	let os = $state([{ id: 3, t: 'q' }, { id: 6, t: 'b' }, { id: 4, t: 'b' }, { id: 2, t: 'b' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { b = 2; xs = [3, 4]; os = [{ id: 6, t: 'b' }, { id: 4, t: 'x y' }, { id: 3, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 7, t: 'a' }; },
		() => { a = 8; s = 'a'; f = true; xs = [7, 4, 3, 8]; os = [{ id: 4, t: 'x y' }, { id: 9, t: 'n' }, { id: 3, t: 'q' }, { id: 6, t: 'x y' }]; o = null; tag = 'svg'; },
		() => { b = 9; xs = [4, 7, 8]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'x y' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li>{s + '!'}{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
