<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	export function send(options) {
		return dispatch('constructor', 1, options);
	}
</script>
