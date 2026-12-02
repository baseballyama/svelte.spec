<script>
	let a = $state(4);
	let b = $state(8);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'q' }, { id: 4, t: 'a' }, { id: 5, t: 'a' }, { id: 6, t: 'x y' }, { id: 3, t: 'a' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { xs = [4, 6]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }, { id: 4, t: 'a' }]; tag = null; },
		() => { s = 'a'; xs = [4, 7]; tag = 'span'; },
		() => { a = 7; b = 6; s = 'q'; xs = [7, 4]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'n' }, { id: 2, t: 'q' }]; tag = null; },
		() => { b = 7; f = false; os = [{ id: 9, t: 'b' }, { id: 2, t: 'cd' }, { id: 4, t: 'a' }]; o = { id: 5, t: 'a' }; },
	];
	let step = 0;
</script>

<output><span class="p {f ? 'on' : 'off'}">{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
