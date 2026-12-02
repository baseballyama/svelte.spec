<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'b' }, { id: 4, t: 'a' }, { id: 1, t: 'x y' }, { id: 6, t: 'a' }, { id: 3, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { s = 'b'; os = [{ id: 6, t: 'q' }, { id: 1, t: 'cd' }, { id: 4, t: 'a' }, { id: 2, t: 'cd' }]; tag = 'svg'; },
		() => { b = 8; s = 'cd'; os = [{ id: 1, t: 'cd' }, { id: 4, t: 'a' }, { id: 6, t: 'b' }]; },
		() => { b = 6; f = true; os = [{ id: 1, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div>v {xs.length} / {a}</div><div>v {xs.length > 4 ? 'big' : 'small'}</div><div>v {a + 1} / {s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
