<script>
	let a = $state(6);
	let b = $state(6);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 6, 2, 1]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 6, t: 'b' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 9; s = 'q'; xs = [6, 4, 8, 7, 2]; os = []; tag = 'span'; },
		() => { a = 6; s = 'x y'; f = true; xs = [5, 1]; os = [{ id: 2, t: 'q' }, { id: 6, t: 'cd' }, { id: 4, t: 'cd' }, { id: 3, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}<div>y z{'m n'}</div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
