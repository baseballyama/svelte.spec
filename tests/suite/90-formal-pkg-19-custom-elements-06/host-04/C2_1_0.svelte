<svelte:options runes customElement={null} />

<script>
	import { setContext } from 'svelte';

	setContext('k', 7);
	setContext('k', 5);
</script>


