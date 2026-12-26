<script>
	import C0 from './C0.svelte';
	import { api } from './api.svelte.js';

	let { bound } = $props();
	let c = $state.raw();
</script>

<svelte:boundary onerror={api.error}>
	<C0 bind:this={() => c, (x) => { c = x; bound(x); }} />
	{#snippet pending()}pending{/snippet}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
