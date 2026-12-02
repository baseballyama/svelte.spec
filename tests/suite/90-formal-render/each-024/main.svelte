<script>
	let a = $state(8);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 2, 5, 1, 6]);
	let os = $state([{ id: 3, t: 'x y' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 3; xs = [2, 5]; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 8, t: 'x y' }; tag = 'section'; },
		() => { b = 5; xs = [5, 2]; os = [{ id: 4, t: 'q' }, { id: 6, t: 'cd' }]; },
		() => { b = 3; s = 'q'; xs = [7, 2, 5]; os = [{ id: 4, t: 'a' }]; tag = 'div'; },
		() => { a = 7; s = 'x y'; xs = [7, 2]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'a' }]; o = { id: 3, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li><em>e</em>{s + '!'}{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
