<script>
	import { getAbortSignal } from 'svelte';
	import C2 from './C2.svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
</script>

{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
<C2 />
