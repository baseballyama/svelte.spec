<script>
	let a = $state(0);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 1; b = 3; xs = [2]; tag = null; },
		() => { xs = [4, 1, 6]; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
