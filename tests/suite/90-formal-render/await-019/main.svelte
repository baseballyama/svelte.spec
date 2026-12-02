<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5, 1, 2, 4, 3]);
	let os = $state([{ id: 1, t: 'a' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { a = 9; f = false; xs = [1, 5]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'a' }; },
		() => { b = 7; s = 'a'; xs = [1]; o = { id: 7, t: 'x y' }; tag = 'b'; },
		() => { a = 4; b = 5; xs = [1, 7, 8]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'q' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
