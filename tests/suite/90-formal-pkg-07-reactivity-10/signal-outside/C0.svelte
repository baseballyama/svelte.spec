<script>
	import { tick, getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	api.then(api.call('tick', () => tick()), (v) => ((V[0] = v), api.call('getAbortSignal', () => getAbortSignal())));
</script>

{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
