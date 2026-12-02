<script>
	let a = $state(8);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([5, 3, 1]);
	let os = $state([]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 3; b = 4; tag = 'b'; },
		() => { b = 3; s = 'b'; xs = [3, 6, 1, 5]; o = { id: 2, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{@html s + ' &amp; ' + a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
