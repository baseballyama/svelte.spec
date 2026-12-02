<script>
	let { thePromise, error } = $props();
</script>

<div>
	error: {error}
	{#await thePromise then _}
		After Resolve: {error}
	{:catch error}
		Rejected: {error}
	{/await}
</div>
