<script>
	let a = $state(3);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 1, 6, 2]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 2, t: 'cd' }, { id: 6, t: 'x y' }, { id: 1, t: 'b' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { s = 'cd'; xs = [4, 5, 2, 1, 3]; tag = 'b'; },
		() => { b = 0; xs = [2, 5, 7, 1, 4, 8]; },
	];
	let step = 0;
</script>

<output><div>{@html s + ' &amp; ' + a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
