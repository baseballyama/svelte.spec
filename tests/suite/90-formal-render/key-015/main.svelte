<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 1; b = 4; o = { id: 2, t: 'x y' }; tag = 'section'; },
		() => { a = 6; xs = [5, 8, 7]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#key f}y z{xs.length}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
