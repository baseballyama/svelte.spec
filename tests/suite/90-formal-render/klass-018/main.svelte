<script>
	let a = $state(2);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 2, t: 'b' }, { id: 5, t: 'x y' }, { id: 4, t: 'b' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 4; b = 4; tag = null; },
		() => { s = 'b'; os = [{ id: 4, t: 'q' }, { id: 1, t: 'x y' }]; o = { id: 7, t: 'b' }; },
		() => { a = 8; b = 3; f = true; xs = [4, 3, 2, 1]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'q' }]; },
		() => { f = false; xs = [7, 4, 2, 1, 3]; os = [{ id: 1, t: 'b' }, { id: 3, t: 'a' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><span class="p {f ? 'on' : 'off'}">{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
