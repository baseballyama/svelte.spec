<script>
	let a = $state(9);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([3, 5, 2]);
	let os = $state([{ id: 5, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 3; s = 'b'; xs = [5, 8, 3, 7]; o = { id: 8, t: 'a' }; },
		() => { a = 6; b = 0; s = 'a'; f = true; xs = [1, 5, 2]; os = [{ id: 5, t: 'x y' }]; },
		() => { a = 4; b = 5; s = 'q'; f = false; xs = [5, 1, 2]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'x y' }]; o = { id: 9, t: 'a' }; tag = 'section'; },
		() => { a = 2; b = 4; xs = [5, 2, 1]; os = []; o = { id: 3, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><span class="p {f ? 'on' : 'off'}">{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
