<svelte:options runes />

<script>
	import { hydratable } from 'svelte';

	hydratable('h', () => 'v');
</script>


