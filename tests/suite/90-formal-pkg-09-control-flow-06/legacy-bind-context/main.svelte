<script>
	const J = (v) => JSON.stringify(v);
	let items = [{ id: 1, name: 'a' }, { id: 2, name: 'b' }, { id: 3, name: 'c' }];
	const steps = [
		() => {  },
		() => { items = [items[2], items[1], items[0]]; },
		() => {  },
	];
	let step = 0;
</script>

<output>{#each items as item}<p>{item.id}|{item.name}</p><input bind:value={item.name}>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
