<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	const result = dispatch('x', 1);
</script>

<p>{typeof dispatch}</p>
