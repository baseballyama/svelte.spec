<script>
	let value = $state('a');
</script>

<input bind:value|trim|anything />
<output>{value}</output>
