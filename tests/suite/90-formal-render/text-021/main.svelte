<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'a' }, { id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { xs = [3, 2]; os = [{ id: 2, t: 'cd' }, { id: 9, t: 'n' }, { id: 5, t: 'a' }]; },
		() => { a = 6; f = true; xs = [8, 3, 2, 7]; },
	];
	let step = 0;
</script>

<output><div>{b + 2 > 6}</div>{f ? null : a % 3}</output>
<button onclick={() => steps[step++]()}>next</button>
