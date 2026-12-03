<script>
	let value = $state('');
</script>

<input bind:value={() => { const g = async () => await value; return value; }, (v) => (value = v)} />
