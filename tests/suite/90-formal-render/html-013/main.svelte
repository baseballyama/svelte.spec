<script>
	let a = $state(2);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([{ id: 3, t: 'cd' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { b = 7; s = 'a'; xs = [7, 1, 8]; os = [{ id: 3, t: 'cd' }, { id: 9, t: 'n' }]; tag = null; },
		() => { s = 'q'; o = { id: 7, t: 'b' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{@html a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
