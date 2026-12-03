<script>
	let value = $state('');
</script>

<input bind:value={() => { const g = async () => await value; return value; }, (v) => { const g = async () => { await 1; }; value = v; }} />
