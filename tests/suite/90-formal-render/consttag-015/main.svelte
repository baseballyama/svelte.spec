<script>
	let a = $state(2);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'b' }, { id: 1, t: 'x y' }, { id: 4, t: 'x y' }, { id: 2, t: 'b' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { s = 'x y'; os = [{ id: 2, t: 'b' }, { id: 6, t: 'x y' }, { id: 1, t: 'x y' }, { id: 4, t: 'x y' }]; o = { id: 1, t: 'q' }; tag = 'span'; },
		() => { b = 0; f = false; xs = [3]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'b' }]; o = { id: 6, t: 'q' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: 'm n' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
