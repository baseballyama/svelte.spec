<script>
	let { q } = $props();
</script>

<svelte:boundary><u>content</u>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><b><svelte:boundary><u>child</u>{#snippet pending()}sole{/snippet}</svelte:boundary></b>{await q('x')}
