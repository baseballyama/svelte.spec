<script>
	let a = $state(5);
	let b = $state(6);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1, 3, 6, 2]);
	let os = $state([{ id: 2, t: 'q' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 3; s = 'a'; xs = [1]; o = { id: 6, t: 'x y' }; tag = 'section'; },
		() => { s = 'cd'; xs = [7, 1]; os = []; o = null; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}<b>{b + 3}</b>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
