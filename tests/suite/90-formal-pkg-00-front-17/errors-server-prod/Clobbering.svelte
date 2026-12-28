<script>
	import { hydratable } from 'svelte';

	hydratable('k', () => 1);
	hydratable('k', () => 2);
</script>
