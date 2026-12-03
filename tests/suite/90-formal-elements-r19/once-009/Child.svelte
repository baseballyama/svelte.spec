<svelte:options customElement="ce-r19-s1-009" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	export function fire(t) {
		dispatch(t);
	}
</script>

<p>r19</p>
