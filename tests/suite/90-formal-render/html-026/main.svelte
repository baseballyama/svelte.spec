<script>
	let a = $state(9);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1, 5, 2, 4]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 6, t: 'b' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { s = 'q'; xs = [4, 5]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; },
		() => { b = 0; s = 'cd'; f = true; xs = [4, 5, 7]; },
	];
	let step = 0;
</script>

<output><div>[{@html s}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
