<script>
	let a = $state(1);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([3, 4]);
	let os = $state([{ id: 3, t: 'b' }, { id: 4, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { s = 'cd'; xs = [3, 7]; os = [{ id: 4, t: 'cd' }, { id: 3, t: 'b' }]; tag = 'span'; },
		() => { a = 3; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }]; o = { id: 7, t: 'b' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div id="k" hidden data-q="{s}" title={f ? null : s + '!'}><em>e</em>{a > 5}</div></output>
<button onclick={() => steps[step++]()}>next</button>
