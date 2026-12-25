<script>
	let value = $state('');
</script>

<input
	bind:value={() => {
		const d = $derived(value + '!');
		console.log(d);
		return d;
	}, (v) => {
		value = v;
	}}
/>
