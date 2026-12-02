<script>
	let a = $state(4);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([3, 6]);
	let os = $state([{ id: 5, t: 'q' }, { id: 2, t: 'q' }, { id: 6, t: 'cd' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { s = 'a'; os = [{ id: 5, t: 'q' }, { id: 2, t: 'q' }]; o = { id: 6, t: 'q' }; tag = 'section'; },
		() => { f = true; xs = [4, 3, 5, 1]; o = null; },
		() => { xs = [7, 4, 8]; },
	];
	let step = 0;
</script>

<output><div hidden data-n={b % 3} data-q="{b > 4 ? 'big' : 'small'}">{!f}</div></output>
<button onclick={() => steps[step++]()}>next</button>
