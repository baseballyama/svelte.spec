<script>
	let a = $state(1);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6, 3, 5, 4]);
	let os = $state([{ id: 2, t: 'q' }, { id: 1, t: 'b' }, { id: 4, t: 'x y' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { b = 5; s = 'a'; xs = [7, 3, 6]; os = []; o = { id: 7, t: 'b' }; tag = 'svg'; },
		() => { a = 4; f = false; xs = [7]; },
		() => { a = 0; o = null; tag = 'span'; },
		() => { a = 2; s = 'q'; os = [{ id: 6, t: 'x y' }, { id: 1, t: 'a' }, { id: 2, t: 'q' }, { id: 4, t: 'a' }, { id: 5, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><div style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
