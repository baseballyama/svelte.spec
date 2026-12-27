<script>
	import { flushSync, untrack } from 'svelte';
	import C1 from './C1.svelte';
	import { V, api } from './api.js';

	api.call('flushSync', () => flushSync());
	(V[0] = api.call('untrack', () => untrack(() => ((V[1] = 5), 'script'))));
	api.say(V[0]);
</script>

{api.none((api.call('flushSync', () => flushSync()), api.say(api.call('untrack', () => untrack(() => V[1])))))}
<C1 />
{api.none((api.say(V[1]), api.call('flushSync', () => flushSync())))}
