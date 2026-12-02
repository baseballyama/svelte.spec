<script>
	let a = $state(6);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { a = 1; b = 2; s = 'a'; f = true; xs = [6, 8, 7]; o = null; tag = 'b'; },
		() => { a = 6; b = 6; xs = [7, 6]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{xs.length}<div data-s={'k'}><section>{#each xs as x (x)}<span>{x}</span>w{xs.length}{/each}</section></div></div></output>
<button onclick={() => steps[step++]()}>next</button>
