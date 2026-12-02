<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([1, 5, 3, 6, 4]);
	let os = $state([{ id: 4, t: 'q' }, { id: 5, t: 'b' }, { id: 2, t: 'x y' }, { id: 1, t: 'q' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 7; b = 4; s = 'x y'; xs = [1, 7]; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }]; },
		() => { b = 8; xs = [8, 7, 1]; },
	];
	let step = 0;
</script>

<output><div>{#key a}<div>{b % 3}</div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
