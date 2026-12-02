<script>
	let a = $state(4);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 3, 2, 6]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 8; b = 7; s = 'a'; xs = [2, 7, 3, 6, 8, 4]; os = [{ id: 2, t: 'a' }, { id: 1, t: 'a' }, { id: 4, t: 'a' }, { id: 3, t: 'cd' }]; o = { id: 7, t: 'q' }; tag = null; },
		() => { a = 5; s = 'x y'; xs = [7, 6, 2, 8, 3]; os = [{ id: 1, t: 'cd' }, { id: 4, t: 'a' }, { id: 9, t: 'n' }, { id: 2, t: 'a' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><span class={[s, f && 'on', { big: a > 4, small: a < 5 }]}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
