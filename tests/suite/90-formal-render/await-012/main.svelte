<script>
	let a = $state(5);
	let b = $state(6);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 1]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { b = 0; o = { id: 7, t: 'q' }; tag = 'span'; },
		() => { s = 'b'; f = true; xs = [7, 6]; o = { id: 4, t: 'a' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
