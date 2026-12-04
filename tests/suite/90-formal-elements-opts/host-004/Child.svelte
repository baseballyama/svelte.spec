<svelte:options customElement="ce-opts-s1-004" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	export function fire(t) {
		dispatch(t);
	}
</script>

<p>opts</p>
