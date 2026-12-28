<script>
	import { hydratable } from 'svelte';

	let { value } = $props();
	hydratable('k', value);
</script>
