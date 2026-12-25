<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ name: 'a', other: 'b' }, { name: 'c', other: 'd' }]);
	let k = $state('name');
	const steps = [
		() => {  },
		() => { k = 'other'; },
		() => {  },
	];
	let step = 0;
</script>

<output>{#each items as item}<p>{item.name}|{item.other}</p><input bind:value={item[k]}>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
