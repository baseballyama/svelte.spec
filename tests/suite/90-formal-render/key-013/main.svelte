<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5, 2]);
	let os = $state([{ id: 3, t: 'a' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { f = true; xs = [8, 5, 2, 7]; os = [{ id: 3, t: 'a' }, { id: 9, t: 'n' }]; tag = 'span'; },
		() => { b = 3; s = 'x y'; xs = [2, 1]; os = [{ id: 3, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div>{#key f}{a * 2}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
