<script>
	let a = $state(8);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'cd' }, { id: 5, t: 'q' }, { id: 1, t: 'a' }, { id: 4, t: 'q' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { b = 0; s = 'cd'; f = false; os = [{ id: 5, t: 'a' }, { id: 4, t: 'x y' }]; o = { id: 3, t: 'q' }; tag = 'div'; },
		() => { s = 'b'; xs = [1, 5, 3]; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }, { id: 4, t: 'x y' }]; o = { id: 2, t: 'cd' }; tag = 'section'; },
		() => { a = 3; s = 'q'; os = [{ id: 9, t: 'n' }, { id: 5, t: 'q' }]; },
		() => { b = 6; s = 'b'; f = true; xs = [7, 5, 1]; os = [{ id: 9, t: 'x y' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div hidden id="k" title={f ? null : 'k'}><b>{b * 2}</b></div></output>
<button onclick={() => steps[step++]()}>next</button>
