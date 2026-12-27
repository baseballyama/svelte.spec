<script>
	import { getAbortSignal } from 'svelte';
	import C7 from './C7.svelte';
	import { V, api } from './api.js';

</script>

<C7 />
{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
