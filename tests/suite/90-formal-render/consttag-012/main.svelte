<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1, 6, 4]);
	let os = $state([{ id: 5, t: 'a' }, { id: 4, t: 'q' }, { id: 2, t: 'b' }, { id: 3, t: 'x y' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { a = 6; xs = [7, 1]; },
		() => { b = 0; f = false; o = { id: 7, t: 'x y' }; },
		() => { s = 'cd'; f = true; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }, { id: 5, t: 'a' }]; },
		() => { a = 3; s = 'x y'; xs = [1, 7, 8]; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }, { id: 4, t: 'a' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: b % 3 > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
