<script>
	let value = $state('hello');
</script>

<input bind:value />
<button onclick={() => (value = 'reset')}>reset</button>
<output>{value}</output>
