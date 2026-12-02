<script>
	let a = $state(0);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([4, 1, 6, 2, 3]);
	let os = $state([{ id: 6, t: 'cd' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { s = 'a'; xs = [3, 1, 2, 6, 4]; os = [{ id: 6, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'svg'; },
		() => { a = 2; b = 3; xs = [7, 2, 3, 1]; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
