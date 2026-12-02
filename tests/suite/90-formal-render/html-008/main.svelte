<script>
	let a = $state(6);
	let b = $state(2);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3, 2, 5, 6, 4]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 4; s = 'q'; f = true; xs = [3]; os = [{ id: 2, t: 'cd' }, { id: 5, t: 'cd' }]; tag = 'span'; },
		() => { a = 1; os = [{ id: 2, t: 'a' }]; o = { id: 4, t: 'a' }; },
		() => { a = 3; b = 4; s = 'x y'; xs = [5, 1, 4]; },
	];
	let step = 0;
</script>

<output><div>{@html s + ' &amp; ' + a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
