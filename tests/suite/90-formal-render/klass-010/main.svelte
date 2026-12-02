<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 6]);
	let os = $state([{ id: 3, t: 'a' }, { id: 6, t: 'q' }, { id: 2, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { f = true; os = [{ id: 3, t: 'a' }]; tag = 'b'; },
		() => { a = 4; f = false; xs = [6, 2]; os = []; },
	];
	let step = 0;
</script>

<output><span class="p q" class:z={a + 1 > 2}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
