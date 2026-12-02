<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 5, 3, 1]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 3; tag = 'svg'; },
		() => { a = 9; b = 7; s = 'q'; f = false; xs = [4]; os = [{ id: 5, t: 'a' }, { id: 2, t: 'b' }]; o = { id: 6, t: 'b' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div id="k" aria-label="n{xs.length}-{s + '!'}"><div data-v={'m n'}>w{b * 2}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
