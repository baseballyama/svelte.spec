<script>
	let a = $state(3);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 5]);
	let os = $state([{ id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 2; xs = [6, 8, 7, 5]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }]; tag = 'div'; },
		() => { a = 3; s = 'q'; xs = [6, 7, 8]; os = [{ id: 1, t: 'x y' }]; tag = null; },
		() => { a = 7; s = 'cd'; f = true; os = [{ id: 1, t: 'a' }]; o = { id: 5, t: 'cd' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
