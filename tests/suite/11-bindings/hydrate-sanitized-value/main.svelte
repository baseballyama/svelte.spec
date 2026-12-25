<script>
	let text = $state('a\nb');
	let number = $state('abc');
</script>

<input bind:value={text} />
<input type="number" bind:value={number} />
<output>{JSON.stringify([text, number])}</output>
