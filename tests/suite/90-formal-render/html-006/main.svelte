<script>
	let a = $state(1);
	let b = $state(4);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 6, 1]);
	let os = $state([{ id: 6, t: 'b' }, { id: 1, t: 'b' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { b = 1; xs = []; os = [{ id: 1, t: 'b' }, { id: 6, t: 'b' }]; tag = 'b'; },
		() => { o = { id: 4, t: 'b' }; tag = 'section'; },
		() => { b = 7; s = 'q'; xs = [1]; os = [{ id: 1, t: 'b' }, { id: 6, t: 'x y' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div>{@html s + ' & ' + a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
