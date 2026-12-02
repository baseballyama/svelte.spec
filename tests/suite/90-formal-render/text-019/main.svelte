<script>
	let a = $state(8);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 4, 1]);
	let os = $state([{ id: 3, t: 'a' }, { id: 1, t: 'x y' }, { id: 6, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 9; b = 5; f = false; os = [{ id: 3, t: 'q' }]; },
		() => { a = 4; b = 9; s = 'q'; xs = [2, 4]; },
		() => { f = true; xs = [7, 2]; },
	];
	let step = 0;
</script>

<output><div>{a % 3}</div><div>{'k'}</div><span>v {'z'} / {a % 3}</span>{f ? null : b}</output>
<button onclick={() => steps[step++]()}>next</button>
