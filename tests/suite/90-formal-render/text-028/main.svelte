<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 1]);
	let os = $state([]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { a = 2; b = 6; s = 'q'; xs = [7, 1, 3]; os = [{ id: 2, t: 'b' }, { id: 1, t: 'b' }]; o = { id: 4, t: 'q' }; },
		() => { a = 5; os = [{ id: 2, t: 'b' }]; o = null; },
		() => { b = 5; s = 'x y'; f = false; xs = [7]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div>{xs.length} / {a + 3}</div><div>v {!f} / {!f}</div></output>
<button onclick={() => steps[step++]()}>next</button>
