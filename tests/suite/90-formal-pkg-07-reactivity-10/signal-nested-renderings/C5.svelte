<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	api.raise('e');
</script>


