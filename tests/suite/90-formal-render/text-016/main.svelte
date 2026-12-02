<script>
	let a = $state(1);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 2, t: 'x y' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 6; b = 8; os = [{ id: 2, t: 'a' }]; o = null; },
		() => { a = 0; b = 5; s = 'x y'; os = [{ id: 9, t: 'n' }, { id: 2, t: 'a' }]; },
		() => { a = 5; b = 4; s = 'b'; f = true; os = [{ id: 2, t: 'a' }, { id: 9, t: 'n' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>n: {'m n'}</div><span>n: {b + 1} / {'m n'}</span></output>
<button onclick={() => steps[step++]()}>next</button>
