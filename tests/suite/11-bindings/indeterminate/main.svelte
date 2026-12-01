<script>
	let checked = $state(false);
	let indeterminate = $state(true);
</script>

<input type="checkbox" bind:checked bind:indeterminate />
<button onclick={() => (indeterminate = true)}>indeterminate</button>
<output>{checked} {indeterminate}</output>
