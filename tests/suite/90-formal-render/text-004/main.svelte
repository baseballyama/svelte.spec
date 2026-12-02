<script>
	let a = $state(0);
	let b = $state(5);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([2, 6]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 7; b = 3; s = 'a'; xs = [2, 7]; },
		() => { b = 5; xs = [2]; },
	];
	let step = 0;
</script>

<output><div>{a + 3 % 2 === 0}</div><span>n: {xs.length > 4 ? 'big' : 'small'}</span></output>
<button onclick={() => steps[step++]()}>next</button>
