<script>
	let a = $state(3);
	let b = $state(1);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1, 3, 5, 4, 2]);
	let os = $state([{ id: 5, t: 'b' }, { id: 6, t: 'a' }, { id: 4, t: 'a' }, { id: 2, t: 'a' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 6; s = 'q'; f = false; os = [{ id: 5, t: 'b' }]; o = { id: 9, t: 'a' }; tag = 'section'; },
		() => { a = 3; b = 4; f = true; xs = [4, 1, 3, 5]; },
		() => { a = 6; b = 9; f = false; xs = [4, 8, 1, 7, 3]; o = null; },
		() => { s = 'x y'; xs = [7, 4]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><div>v {s + '!'} / {s + '!'}</div><div>v {b}</div>{f ? null : b % 3}</output>
<button onclick={() => steps[step++]()}>next</button>
