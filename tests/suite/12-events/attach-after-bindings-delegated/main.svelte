<script>
	let value = $state('');
</script>

<input bind:value oninput={() => console.log('oninput', value)} />
