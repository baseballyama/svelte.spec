<script>
	import { getAbortSignal } from 'svelte';
	import C5 from './C5.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
</script>

<C5 />
