<svelte:options customElement="ce-t-dispatcher-creation" />

<script>
	import { createEventDispatcher, onMount } from 'svelte';

	const dispatch = createEventDispatcher();
	dispatch('custom', 'script');
	onMount(() => {
		dispatch('custom', 'mounted');
		dispatch('custom');
	});
</script>
