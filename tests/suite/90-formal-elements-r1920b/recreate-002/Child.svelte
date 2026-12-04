<svelte:options customElement="ce-r1920b-re-s1-002" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	export function fire(t) {
		dispatch(t);
	}
</script>

<p>r1920b</p>
