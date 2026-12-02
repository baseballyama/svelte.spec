<script>
	let a = $state(1);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => {},
		() => { a = 9; s = 'q'; xs = [2, 4]; },
		() => { a = 8; b = 4; xs = [7, 8, 2]; o = { id: 6, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}<div><span>{b % 3 > 4 ? 'big' : 'small'}</span></div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
