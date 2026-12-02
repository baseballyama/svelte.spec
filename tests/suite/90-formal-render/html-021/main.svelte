<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3, 2, 1, 6]);
	let os = $state([{ id: 5, t: 'x y' }]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; b = 8; s = 'cd'; f = true; xs = [3, 4, 2]; o = { id: 5, t: 'q' }; tag = 'section'; },
		() => { b = 5; xs = [3, 7, 8, 4]; },
	];
	let step = 0;
</script>

<output><div>[{@html s + ' &amp; ' + a}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
