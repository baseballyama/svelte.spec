<script>
	let a = $state(0);
	let b = $state(0);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([1, 6, 2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { b = 8; f = false; xs = []; os = [{ id: 5, t: 'q' }]; o = { id: 9, t: 'a' }; },
		() => { s = 'x y'; xs = [4, 1, 5, 6, 2]; o = null; },
	];
	let step = 0;
</script>

<output><span>{b % 3} / {b * 2}</span><div>v {'m n'}</div>{f ? null : a * 2}</output>
<button onclick={() => steps[step++]()}>next</button>
