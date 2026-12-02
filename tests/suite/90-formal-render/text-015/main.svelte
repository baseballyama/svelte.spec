<script>
	let a = $state(5);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 4, 5]);
	let os = $state([{ id: 6, t: 'a' }, { id: 1, t: 'x y' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { f = false; xs = [3, 7]; },
		() => { a = 8; b = 4; f = true; xs = [3]; os = [{ id: 6, t: 'q' }]; },
		() => { b = 5; s = 'q'; xs = [7, 8, 3]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><span>n: {s + '!'} / {b * 2}</span><span>v {s} / {s}</span><span>n: {b % 3 > 4 ? 'big' : 'small'}</span>{f ? null : a + 1}</output>
<button onclick={() => steps[step++]()}>next</button>
