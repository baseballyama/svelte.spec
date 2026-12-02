<script>
	let a = $state(5);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'b' }, { id: 1, t: 'b' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 0; s = 'b'; xs = [1, 5]; os = [{ id: 3, t: 'cd' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }]; },
		() => { xs = [1, 7, 5]; os = [{ id: 9, t: 'a' }, { id: 3, t: 'cd' }]; o = { id: 5, t: 'q' }; tag = 'b'; },
		() => { b = 4; s = 'cd'; xs = [8, 1, 7, 5]; os = [{ id: 2, t: 'a' }, { id: 3, t: 'q' }, { id: 1, t: 'q' }, { id: 4, t: 'cd' }, { id: 5, t: 'b' }]; o = { id: 1, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#if b * 2 > 2}<i>{s}</i>{/if}<div data-v={f}><em>e</em>{xs.length}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
