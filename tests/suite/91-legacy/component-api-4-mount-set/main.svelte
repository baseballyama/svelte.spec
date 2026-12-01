<script>
	import { createEventDispatcher } from 'svelte';
	export let value = 1;
	export function fire() {
		dispatch('ping', value);
	}
	const dispatch = createEventDispatcher();
</script>

<p>{value}</p>
