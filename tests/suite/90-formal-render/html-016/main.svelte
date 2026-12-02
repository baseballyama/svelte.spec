<script>
	let a = $state(0);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 1; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; o = { id: 2, t: 'cd' }; tag = 'span'; },
		() => { b = 6; f = true; os = [{ id: 9, t: 'q' }, { id: 3, t: 'a' }]; o = { id: 9, t: 'x y' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>[{@html s + ' & ' + a}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
