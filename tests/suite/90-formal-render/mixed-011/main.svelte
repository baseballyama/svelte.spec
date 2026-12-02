<script>
	let a = $state(8);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 3, 5, 1, 2]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 2; b = 6; xs = [3, 5, 6]; },
		() => { a = 5; s = 'q'; f = true; tag = 'svg'; },
		() => { b = 4; s = 'cd'; f = false; xs = [8, 6, 5, 3, 7]; o = null; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x (x)}<span>{x}</span><div data-s={s}>y z{f}</div>{/each}</section><section>{#each xs as x (x)}<span>{x}</span><section>{#each xs as x}<span>{x}</span>w{xs.length > 4 ? 'big' : 'small'}{/each}</section>{/each}</section></div></output>
<button onclick={() => steps[step++]()}>next</button>
