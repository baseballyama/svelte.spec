<script>
	let value = $state('');
	let type = $state('text');
</script>

<input {type} bind:value />
<button onclick={() => (type = 'checkbox')}>checkbox</button>
<button onclick={() => (value = 'x')}>x</button>
<output>{value}</output>
