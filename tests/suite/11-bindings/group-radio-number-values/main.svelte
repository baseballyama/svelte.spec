<script>
	let n = $state(2);
</script>

<input type="radio" bind:group={n} value={1} />
<input type="radio" bind:group={n} value={2} />
<input type="radio" bind:group={n} value={'1'} />
<output>{typeof n}:{n}</output>
