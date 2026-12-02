<script>
	let a = $state(4);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'cd' }]);
	let o = $state({ id: 1, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { b = 7; os = [{ id: 9, t: 'n' }, { id: 3, t: 'q' }]; tag = 'svg'; },
		() => { b = 4; s = 'a'; f = true; xs = [2, 5, 1]; os = [{ id: 4, t: 'q' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><span class:big={b * 2 % 2 === 0}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
