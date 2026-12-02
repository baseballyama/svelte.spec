<script>
	let a = $state(9);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6, 4, 3, 5, 1]);
	let os = $state([{ id: 4, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 7; b = 1; f = false; xs = []; os = [{ id: 3, t: 'x y' }, { id: 5, t: 'b' }]; o = { id: 2, t: 'b' }; tag = 'b'; },
		() => { xs = [5, 4, 6, 2]; os = []; o = null; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#key f}<div data-v={a % 3}><div><span>{!f}</span></div></div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
