<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 1; b = 0; s = 'x y'; xs = [7, 8, 6]; os = [{ id: 2, t: 'a' }]; o = { id: 9, t: 'q' }; tag = 'b'; },
		() => { f = true; os = [{ id: 2, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'cd' }; },
		() => { a = 0; f = false; xs = [7, 8]; o = { id: 7, t: 'a' }; },
	];
	let step = 0;
</script>

<output><span>{s + '!'} / {!f}</span><span>n: {a * 2}</span></output>
<button onclick={() => steps[step++]()}>next</button>
