<script>
	let a = $state(9);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { b = 1; xs = [2, 3, 4, 6, 5]; o = null; tag = 'span'; },
		() => { a = 2; s = 'b'; f = true; xs = [2, 3, 6, 4]; os = [{ id: 6, t: 'b' }, { id: 4, t: 'b' }, { id: 3, t: 'x y' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x}<span>{x}</span>{#key b}w{xs.length}{/key}{/each}</section><div data-s={'m n'}><em>e</em>{a % 2 === 0}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
