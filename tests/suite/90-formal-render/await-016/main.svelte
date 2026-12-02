<script>
	let a = $state(7);
	let b = $state(5);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 9, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 4; s = 'b'; os = [{ id: 1, t: 'a' }, { id: 4, t: 'x y' }, { id: 3, t: 'x y' }, { id: 6, t: 'x y' }, { id: 5, t: 'q' }]; tag = 'svg'; },
		() => { a = 2; os = [{ id: 9, t: 'n' }, { id: 1, t: 'a' }, { id: 4, t: 'x y' }]; },
		() => { b = 8; os = [{ id: 9, t: 'cd' }]; o = { id: 2, t: 'x y' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
