<script>
	let a = $state(1);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 1, t: 'b' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 7; b = 2; xs = [8, 2, 7]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'b' }]; o = { id: 2, t: 'x y' }; },
		() => { a = 5; b = 3; xs = [2, 7, 8]; os = [{ id: 5, t: 'b' }, { id: 6, t: 'q' }, { id: 3, t: 'a' }]; tag = 'b'; },
		() => { b = 9; f = true; os = [{ id: 5, t: 'cd' }, { id: 6, t: 'q' }]; o = { id: 6, t: 'q' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>v {s + '!'}</div><div>v {b + 3}</div></output>
<button onclick={() => steps[step++]()}>next</button>
