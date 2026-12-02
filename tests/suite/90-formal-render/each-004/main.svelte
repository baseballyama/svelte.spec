<script>
	let a = $state(8);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([3]);
	let os = $state([{ id: 3, t: 'q' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 0; xs = [7, 3]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }]; o = { id: 1, t: 'q' }; },
		() => { xs = [3]; o = { id: 1, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><ul>{#each os as { id, t }, i (id)}<li data-id={id}>{t}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
