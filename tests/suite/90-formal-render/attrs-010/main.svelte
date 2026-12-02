<script>
	let a = $state(3);
	let b = $state(0);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { s = 'cd'; },
		() => { b = 8; f = false; },
	];
	let step = 0;
</script>

<output><div hidden data-n={b * 2} id="k" aria-label="n{b * 2}-{s + '!'}"><i>{b % 3 > 4 ? 'big' : 'small'}</i></div></output>
<button onclick={() => steps[step++]()}>next</button>
