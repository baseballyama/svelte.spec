<script>
	let a = $state(4);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 1]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 6, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { a = 6; s = 'b'; f = true; xs = [1, 6, 7]; o = { id: 5, t: 'cd' }; tag = 'span'; },
		() => { a = 5; b = 6; os = [{ id: 3, t: 'a' }, { id: 1, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each os as item, i (item.id)}<li data-id={item.id}>{item.t}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
