<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 8; b = 8; s = 'b'; f = true; xs = [1, 5, 6, 3]; tag = 'svg'; },
		() => { a = 1; s = 'q'; xs = [5, 1, 6, 3]; os = [{ id: 1, t: 'b' }, { id: 9, t: 'n' }]; tag = 'span'; },
		() => { a = 0; b = 5; s = 'cd'; f = false; xs = [8, 7, 5]; os = [{ id: 9, t: 'x y' }, { id: 1, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><div id="k" aria-label="n{b}-{'k'}" data-n={b + 3} title={f ? null : 'z'}><span>{b % 3}</span></div></output>
<button onclick={() => steps[step++]()}>next</button>
