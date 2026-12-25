<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ id: 1, name: 'a' }, { id: 2, name: 'b' }, { id: 3, name: 'c' }]);
	const steps = [
		() => { items.reverse(); },
		() => {  },
		() => { items.shift(); },
		() => {  },
	];
	let step = 0;
</script>

<output>{#each items as item, i (item.id)}<p>{i}|{item.id}|{item.name}</p><input bind:value={items[i].name}>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
