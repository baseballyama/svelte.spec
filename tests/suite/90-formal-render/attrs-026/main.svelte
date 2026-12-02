<script>
	let a = $state(8);
	let b = $state(2);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'q' }, { id: 1, t: 'b' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { b = 7; s = 'cd'; xs = [6, 3, 5, 1, 4]; o = { id: 6, t: 'q' }; tag = 'div'; },
		() => { a = 6; xs = [8, 7, 6, 3]; os = [{ id: 1, t: 'b' }, { id: 2, t: 'q' }]; o = { id: 9, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div hidden aria-label="n{xs.length}-{s}" data-q="{s}"><em>e</em>{'m n'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
