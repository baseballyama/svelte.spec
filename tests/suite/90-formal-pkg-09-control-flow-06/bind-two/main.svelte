<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ name: 'a' }, { name: 'b' }]);
	const steps = [
		() => {  },
		() => {  },
		() => {  },
	];
	let step = 0;
</script>

<output>{#each items as item, i}<p>{item.name}</p><input bind:value={item.name}><input bind:value={items[i].name}>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
