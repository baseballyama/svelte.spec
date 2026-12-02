<script>
	let a = $state(2);
	let b = $state(4);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 1, 5, 6, 3]);
	let os = $state([{ id: 6, t: 'a' }, { id: 5, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 1; b = 2; xs = [1, 7, 5, 4, 6, 3]; o = { id: 4, t: 'b' }; },
		() => { a = 0; b = 0; s = 'a'; f = false; xs = [1, 7, 8, 5]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }, { id: 5, t: 'b' }]; tag = 'div'; },
		() => { xs = [1, 7]; os = [{ id: 6, t: 'a' }]; o = { id: 8, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div aria-label="n{b + 1}-{b + 1 > 4 ? 'big' : 'small'}" id="k">{s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
