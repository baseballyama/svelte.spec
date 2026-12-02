<script>
	let a = $state(1);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([3, 6, 2]);
	let os = $state([{ id: 3, t: 'b' }, { id: 2, t: 'b' }, { id: 4, t: 'a' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 6, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { os = [{ id: 2, t: 'b' }, { id: 3, t: 'b' }]; o = { id: 9, t: 'x y' }; tag = 'span'; },
		() => { a = 3; s = 'b'; xs = [6, 3, 4]; os = [{ id: 3, t: 'b' }, { id: 2, t: 'b' }]; o = null; },
		() => { b = 8; f = true; xs = [8, 6, 7]; o = { id: 2, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><ul>{#each os as { id, t }, i (id)}<li data-id={id}>{t}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
