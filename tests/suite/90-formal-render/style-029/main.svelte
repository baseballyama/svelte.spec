<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 4; b = 6; s = 'q'; xs = [3, 6]; os = [{ id: 1, t: 'cd' }, { id: 2, t: 'a' }, { id: 9, t: 'n' }]; },
		() => { a = 6; b = 7; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
