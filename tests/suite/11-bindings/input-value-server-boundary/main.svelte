<script>
	let empty = $state('');
	let zero = $state(0);
	let quote = $state('a"b&c');
</script>

<input bind:value={empty} />
<input type="number" bind:value={zero} />
<input type="range" bind:value={zero} />
<input bind:value={quote} />
