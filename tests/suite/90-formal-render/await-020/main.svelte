<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 1, t: 'a' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { b = 8; s = 'a'; f = true; os = [{ id: 4, t: 'x y' }]; tag = 'div'; },
		() => { b = 5; s = 'q'; xs = [7, 8, 3]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'x y' }]; o = null; },
		() => { a = 1; b = 0; s = 'cd'; xs = [8, 7]; os = [{ id: 5, t: 'b' }, { id: 3, t: 'x y' }, { id: 6, t: 'a' }, { id: 4, t: 'a' }]; tag = 'svg'; },
		() => { a = 2; xs = [7, 8]; os = [{ id: 5, t: 'b' }, { id: 4, t: 'b' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }, { id: 3, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
