<script>
	let pending = null;
</script>

<svelte:boundary {pending}>
	<p>{await 'awaited'}</p>
</svelte:boundary>
