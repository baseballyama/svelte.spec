<script>
	let a = $state(7);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 3, 4, 6]);
	let os = $state([{ id: 3, t: 'q' }, { id: 5, t: 'cd' }, { id: 4, t: 'q' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { b = 3; s = 'a'; xs = [3, 7, 1, 4]; os = [{ id: 5, t: 'cd' }, { id: 1, t: 'b' }, { id: 4, t: 'q' }, { id: 3, t: 'b' }]; o = { id: 6, t: 'a' }; },
		() => { a = 5; b = 5; s = 'b'; os = [{ id: 5, t: 'q' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }]; tag = 'div'; },
		() => { a = 6; s = 'x y'; xs = [3, 7, 8, 1]; os = [{ id: 5, t: 'q' }, { id: 9, t: 'n' }]; o = null; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}y z{b % 3}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
