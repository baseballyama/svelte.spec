<script>
	let value = $state('');
</script>

<input
	bind:value={() => value, (v) => {
		const s = $state(1);
		value = v + s;
	}}
/>
