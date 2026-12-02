<script>
	let a = $state(6);
	let b = $state(6);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 0; f = true; },
		() => { a = 8; xs = [3, 2, 1, 5]; o = { id: 5, t: 'a' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each os as item, i (item.id)}<li data-id={item.id}>{item.t}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
