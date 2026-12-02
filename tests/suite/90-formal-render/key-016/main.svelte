<script>
	let a = $state(1);
	let b = $state(3);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 1, t: 'cd' }, { id: 5, t: 'q' }, { id: 4, t: 'b' }, { id: 6, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 2; b = 0; f = true; os = [{ id: 5, t: 'q' }, { id: 2, t: 'cd' }, { id: 4, t: 'b' }, { id: 9, t: 'n' }, { id: 6, t: 'b' }, { id: 1, t: 'cd' }]; },
		() => { a = 7; os = [{ id: 6, t: 'b' }, { id: 5, t: 'q' }, { id: 1, t: 'b' }, { id: 4, t: 'q' }, { id: 2, t: 'cd' }, { id: 9, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#key f}y z{b * 2}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
