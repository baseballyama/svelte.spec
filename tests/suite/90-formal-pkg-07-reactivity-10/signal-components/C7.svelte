<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

</script>

{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
