<script>
	let a = $state(5);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 4, t: 'q' }, { id: 1, t: 'a' }, { id: 6, t: 'x y' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 0; b = 9; s = 'q'; os = [{ id: 1, t: 'a' }, { id: 4, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'x y' }; },
		() => { a = 1; b = 4; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }]; },
		() => { b = 6; f = true; xs = []; os = [{ id: 9, t: 'x y' }, { id: 4, t: 'q' }]; o = { id: 3, t: 'a' }; },
	];
	let step = 0;
</script>

<output><ul>{#each os as item, i (item.id)}<li data-id={item.id}>{item.t}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
