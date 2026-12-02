<script>
	let a = $state(3);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([1, 2, 5, 3, 4]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'q' }, { id: 3, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { tag = 'span'; },
		() => { b = 2; s = 'a'; f = true; xs = [6, 1]; tag = null; },
		() => { a = 5; b = 9; f = false; xs = [1, 6]; os = [{ id: 2, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div aria-label="n{b + 1}-{s + '!'}" id="k" data-n={a} title={f ? null : s + '!'}>{b + 1 % 2 === 0}</div></output>
<button onclick={() => steps[step++]()}>next</button>
