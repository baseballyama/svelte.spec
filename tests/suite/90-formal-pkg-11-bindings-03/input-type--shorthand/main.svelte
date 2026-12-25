<script>
	let v = $state();
	let type = $state('a');
</script>

<input {type} bind:clientWidth={v} />
