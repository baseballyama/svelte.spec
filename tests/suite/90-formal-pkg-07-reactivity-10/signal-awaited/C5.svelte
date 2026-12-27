<script>
	import { getAbortSignal } from 'svelte';
	import { V, api } from './api.js';

</script>

{api.none(V[3] = await api.host(3), (api.say(V[3]), api.call('getAbortSignal', () => getAbortSignal())))}
{api.none(api.call('getAbortSignal', () => getAbortSignal()))}
