<script>
	function pick(snippet) {
		console.log('pending');
		return snippet;
	}
</script>

{#snippet loading()}<p>loading</p>{/snippet}

<svelte:boundary pending={pick(loading)}><p>content</p></svelte:boundary>
