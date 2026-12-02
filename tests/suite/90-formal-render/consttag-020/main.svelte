<script>
	let a = $state(2);
	let b = $state(6);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 3, 1, 2]);
	let os = $state([{ id: 4, t: 'b' }, { id: 2, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 1; f = true; xs = [3]; os = [{ id: 4, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'a' }; tag = 'svg'; },
		() => { a = 5; s = 'x y'; f = false; xs = [7, 3, 8]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }]; o = null; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: a > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
