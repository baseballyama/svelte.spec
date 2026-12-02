<script>
	let a = $state(6);
	let b = $state(0);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([3]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { o = { id: 7, t: 'cd' }; },
		() => { a = 1; b = 7; xs = [7, 8, 3]; tag = 'svg'; },
		() => { a = 6; b = 1; s = 'q'; xs = [6]; o = { id: 5, t: 'cd' }; },
		() => { b = 0; f = false; xs = [1, 2, 3]; os = [{ id: 2, t: 'q' }, { id: 5, t: 'b' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>[{@html f ? null : s}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
