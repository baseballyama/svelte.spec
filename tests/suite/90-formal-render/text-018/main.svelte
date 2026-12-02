<script>
	let a = $state(8);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([3, 4, 6, 5]);
	let os = $state([{ id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 3; s = 'a'; xs = [4, 3]; tag = 'svg'; },
		() => { a = 8; b = 0; xs = [7, 8, 4]; os = [{ id: 1, t: 'cd' }]; },
		() => { s = 'cd'; f = true; xs = [4]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><span>n: {xs.length}</span><div>n: {f} / {b * 2}</div></output>
<button onclick={() => steps[step++]()}>next</button>
