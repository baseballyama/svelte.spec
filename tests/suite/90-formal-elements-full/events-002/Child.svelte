<svelte:options customElement="ce-ff-ev-002" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	export function fire(t) {
		dispatch(t, 'c');
	}
</script>

<b>events</b>
