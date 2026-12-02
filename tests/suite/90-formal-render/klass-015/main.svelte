<script>
	let a = $state(7);
	let b = $state(3);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([4, 2, 3, 5, 6]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 2; b = 6; xs = [2, 3, 4, 7]; },
		() => { os = [{ id: 2, t: 'a' }, { id: 3, t: 'cd' }, { id: 4, t: 'q' }, { id: 5, t: 'a' }, { id: 1, t: 'x y' }]; o = { id: 9, t: 'cd' }; tag = 'b'; },
		() => { a = 5; f = false; xs = [2]; os = [{ id: 5, t: 'cd' }, { id: 3, t: 'a' }, { id: 4, t: 'x y' }, { id: 9, t: 'n' }, { id: 1, t: 'cd' }, { id: 2, t: 'a' }]; tag = 'div'; },
		() => { s = 'a'; xs = [2, 7]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'q' }]; o = { id: 4, t: 'q' }; },
	];
	let step = 0;
</script>

<output><span class="p {f ? 'on' : 'off'}">{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
