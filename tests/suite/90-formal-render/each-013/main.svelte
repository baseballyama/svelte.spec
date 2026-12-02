<script>
	let a = $state(1);
	let b = $state(8);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([3, 1, 5, 2, 4]);
	let os = $state([{ id: 4, t: 'b' }, { id: 5, t: 'a' }, { id: 1, t: 'q' }]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { b = 9; xs = [3, 7, 8]; os = [{ id: 4, t: 'b' }, { id: 1, t: 'q' }, { id: 5, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 5, t: 'a' }; tag = 'section'; },
		() => { b = 1; s = 'cd'; xs = [8, 3, 7]; os = [{ id: 9, t: 'a' }, { id: 5, t: 'a' }, { id: 1, t: 'q' }, { id: 4, t: 'b' }]; },
		() => { a = 5; b = 4; f = false; xs = [2]; os = [{ id: 1, t: 'x y' }, { id: 5, t: 'b' }, { id: 9, t: 'x y' }]; o = { id: 7, t: 'a' }; tag = 'b'; },
		() => { a = 4; b = 2; s = 'b'; os = [{ id: 1, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li><em>e</em>{a % 3 > 2}{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
