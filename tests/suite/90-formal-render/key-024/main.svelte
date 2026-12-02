<script>
	let a = $state(1);
	let b = $state(9);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5, 4, 1]);
	let os = $state([]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 2; b = 6; s = 'cd'; xs = [4, 7, 1, 5]; },
		() => { a = 5; s = 'b'; f = true; xs = [1]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#key a}<div>w{!f}</div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
