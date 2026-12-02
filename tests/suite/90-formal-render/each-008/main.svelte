<script>
	let a = $state(1);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 4, 3, 1, 2]);
	let os = $state([]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 4; s = 'a'; xs = [3, 5, 2, 4, 1]; os = [{ id: 5, t: 'q' }, { id: 1, t: 'a' }, { id: 4, t: 'b' }]; o = null; },
		() => { a = 7; b = 2; xs = [2, 5, 4, 3, 1]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }, { id: 1, t: 'a' }, { id: 5, t: 'q' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each os as item, i}<li data-id={item.id}>{item.t}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
