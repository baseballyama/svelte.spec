<script>
	const kept = s;
</script>

{#snippet s()}x{/snippet}

<p>{typeof s} {kept === s}</p>
