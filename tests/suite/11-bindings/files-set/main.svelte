<script>
	let files = $state();
	let other = $state();
</script>

<input type="file" bind:files />
<input type="file" bind:files={other} />
<button onclick={() => (other = files)}>copy</button>
