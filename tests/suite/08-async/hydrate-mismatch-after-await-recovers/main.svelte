<script>
	import { hydrate, unmount, tick } from 'svelte';
	import Self from './Field.svelte';

	export const api = { hydrate, unmount, tick, Self };
</script>

<Self />
