<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ address: { city: 'a' }, tags: [{ t: 'b' }] }, { address: { city: 'c' }, tags: [{ t: 'd' }] }]);
	const steps = [
		() => {  },
		() => {  },
		() => { items[0].address = { city: 'e' }; },
		() => {  },
	];
	let step = 0;
</script>

<output>{#each items as { address, tags: [first] }}<p>{address.city}|{first.t}</p><input bind:value={address.city}><input bind:value={first.t}>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
