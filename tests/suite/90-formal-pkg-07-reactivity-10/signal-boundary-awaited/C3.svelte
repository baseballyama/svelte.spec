<script>
	import { tick, getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

	api.call('getAbortSignal', () => getAbortSignal());
	V[3] = await api.call('tick', () => tick());
	api.say(V[3]);
	api.call('getAbortSignal', () => getAbortSignal());
</script>


