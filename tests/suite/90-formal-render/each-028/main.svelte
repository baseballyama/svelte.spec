<script>
	let a = $state(5);
	let b = $state(3);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'b' }, { id: 2, t: 'cd' }, { id: 6, t: 'a' }, { id: 1, t: 'cd' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { b = 7; s = 'q'; xs = [1, 2, 5]; o = null; },
		() => { s = 'x y'; xs = [1]; os = [{ id: 6, t: 'x y' }, { id: 4, t: 'a' }, { id: 2, t: 'x y' }]; tag = 'span'; },
		() => { a = 0; s = 'cd'; f = true; xs = [7, 1, 8]; os = [{ id: 6, t: 'x y' }, { id: 9, t: 'n' }]; tag = null; },
		() => { s = 'a'; f = false; xs = [7, 8]; o = { id: 8, t: 'cd' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><ul>{#each os as item, i (item.id)}<li data-id={item.id}>{item.t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
