<svelte:options customElement="ce-f-p1905-events-reconnect" />

<script>
	import { createEventDispatcher, onMount } from 'svelte';

	const dispatch = createEventDispatcher();
	dispatch('script', "during");
	onMount(() => dispatch('mounted', "after"));
	export function fire(type, detail) {
		dispatch(type, detail);
	}
</script>
