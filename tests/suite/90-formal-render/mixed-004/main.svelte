<script>
	let a = $state(1);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([1, 4, 2]);
	let os = $state([{ id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { b = 8; s = 'q'; xs = [2, 4, 1]; },
		() => { s = 'x y'; xs = [2, 8, 4, 7, 1]; os = [{ id: 4, t: 'b' }, { id: 9, t: 'n' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div>w{a % 3 > 4 ? 'big' : 'small'}<i>{xs.length > 3}</i></div></output>
<button onclick={() => steps[step++]()}>next</button>
