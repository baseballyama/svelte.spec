<script>
	let a = $state(3);
	let b = $state(8);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { os = [{ id: 5, t: 'a' }, { id: 4, t: 'x y' }, { id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 6, t: 'cd' }]; o = { id: 4, t: 'b' }; tag = 'section'; },
		() => { s = 'a'; },
		() => { a = 1; b = 4; f = false; xs = [7, 5]; os = [{ id: 4, t: 'b' }, { id: 2, t: 'b' }, { id: 1, t: 'a' }, { id: 5, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><span class class:p={b > 4}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
