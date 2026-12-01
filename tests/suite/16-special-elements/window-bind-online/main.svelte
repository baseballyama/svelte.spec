<script>
	let online = $state('unknown');
</script>

<svelte:window bind:online />
<output>{online}</output>
