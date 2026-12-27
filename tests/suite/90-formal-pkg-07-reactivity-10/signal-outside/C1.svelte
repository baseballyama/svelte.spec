<script>
	import { getAbortSignal } from 'svelte';
	import C2 from './C2.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
</script>

<C2 />
