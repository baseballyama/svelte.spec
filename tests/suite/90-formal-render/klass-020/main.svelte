<script>
	let a = $state(7);
	let b = $state(7);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6, 5]);
	let os = $state([{ id: 3, t: 'a' }, { id: 5, t: 'a' }, { id: 2, t: 'a' }, { id: 1, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 5; b = 4; s = 'b'; xs = [6]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'a' }, { id: 3, t: 'cd' }]; tag = 'svg'; },
		() => { b = 0; xs = [7, 6]; os = [{ id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><span class={f ? null : 'p'}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
