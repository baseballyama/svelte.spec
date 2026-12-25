<script>
	import { hydrate, unmount } from 'svelte';
	import List from './List.svelte';

	export const api = { hydrate, unmount, List };
</script>

<List />
