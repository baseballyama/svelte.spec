<svelte:options runes css="injected" />

<script>
	import { hydratable } from 'svelte';

	hydratable('h', () => 'v');
</script>

<svelte:head><meta name={'last'} /></svelte:head>

<style>
	:global(p) {
		--c3: 1;
	}
</style>
