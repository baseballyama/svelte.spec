<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'a' }, { id: 3, t: 'cd' }, { id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 0; b = 2; os = [{ id: 6, t: 'cd' }, { id: 3, t: 'x y' }]; },
		() => { a = 5; f = true; os = [{ id: 6, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
