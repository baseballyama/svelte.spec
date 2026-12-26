<script>
	import C0 from './C0.svelte';
	import { api } from './api.svelte.js';
</script>

<svelte:boundary onerror={api.error}>
	<C0 />
	{#snippet pending()}pending{/snippet}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
