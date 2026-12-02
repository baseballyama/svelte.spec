<script>
	let a = $state(8);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([3, 4]);
	let os = $state([{ id: 4, t: 'a' }, { id: 3, t: 'a' }, { id: 6, t: 'a' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { b = 2; s = 'a'; xs = [3, 4, 7]; os = [{ id: 4, t: 'cd' }, { id: 5, t: 'a' }, { id: 6, t: 'a' }, { id: 3, t: 'a' }]; o = null; },
		() => { b = 0; f = true; xs = [4, 3]; o = { id: 9, t: 'b' }; },
		() => { a = 0; s = 'q'; xs = [7, 4]; os = [{ id: 4, t: 'x y' }, { id: 3, t: 'a' }, { id: 6, t: 'a' }, { id: 5, t: 'b' }]; },
		() => { f = false; xs = [2, 3]; os = [{ id: 6, t: 'a' }, { id: 3, t: 'a' }, { id: 4, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'b' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>v {b + 3 > 4 ? 'big' : 'small'} / {b}</div>{f ? null : a % 3}</output>
<button onclick={() => steps[step++]()}>next</button>
