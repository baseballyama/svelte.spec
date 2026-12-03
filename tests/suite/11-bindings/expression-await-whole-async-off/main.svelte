<script>
	let x = $state(Promise.resolve(''));
</script>

<input bind:value={await x} />
