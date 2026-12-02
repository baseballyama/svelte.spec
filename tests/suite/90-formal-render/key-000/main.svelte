<script>
	let a = $state(6);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([3, 4, 6, 5, 2]);
	let os = $state([{ id: 1, t: 'b' }, { id: 2, t: 'q' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 0; b = 3; xs = [3, 7]; os = [{ id: 1, t: 'b' }, { id: 2, t: 'q' }]; },
		() => { b = 6; s = 'x y'; f = true; os = [{ id: 1, t: 'a' }]; tag = 'span'; },
		() => { b = 9; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div>{#key a}{'m n'}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
