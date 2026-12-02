<script>
	let a = $state(2);
	let b = $state(2);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6, 3, 5, 4, 2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 6; b = 5; s = 'cd'; f = false; xs = [5]; tag = 'section'; },
		() => { a = 2; b = 7; f = true; xs = [6, 4, 2, 1, 5]; tag = 'svg'; },
		() => { a = 3; s = 'x y'; f = false; xs = [2, 6, 4]; o = { id: 6, t: 'a' }; },
		() => { a = 1; xs = [2, 7]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#if !f}{s}{:else if !f}y z{b * 2}{:else}y z{a}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
