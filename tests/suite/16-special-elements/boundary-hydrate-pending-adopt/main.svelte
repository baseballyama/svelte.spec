<script>
	// The instance script runs before the template is hydrated: in hydrate mode this finds the
	// server-rendered pending snippet.
	export const server_node = document.querySelector('p.loading');
	let { resolve } = $props();
	const promise = new Promise((f) => (resolve.current = f));
</script>

<svelte:boundary>
	<p>{await promise}</p>
	{#snippet pending()}<p class="loading">loading</p>{/snippet}
</svelte:boundary>
