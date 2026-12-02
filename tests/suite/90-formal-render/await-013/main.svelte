<script>
	let a = $state(4);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 5, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { xs = []; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'b' }; },
		() => { xs = [6, 2, 3]; os = [{ id: 5, t: 'x y' }]; o = { id: 8, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
