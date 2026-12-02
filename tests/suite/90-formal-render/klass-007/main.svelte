<script>
	let a = $state(7);
	let b = $state(9);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1, 6, 4, 5]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 2, t: 'q' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 4; b = 7; s = 'b'; xs = [1, 7, 6]; os = [{ id: 4, t: 'x y' }, { id: 9, t: 'n' }, { id: 3, t: 'x y' }, { id: 2, t: 'q' }]; },
		() => { a = 2; b = 2; xs = [1, 7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }, { id: 4, t: 'q' }]; tag = 'section'; },
		() => { f = false; xs = [2, 1, 4]; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }, { id: 3, t: 'a' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><span class="p {f ? 'on' : 'off'}">{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
