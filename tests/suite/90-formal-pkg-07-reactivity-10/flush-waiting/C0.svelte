<script>
	import { flushSync, tick, settled } from 'svelte';
	import { V, api } from './api.js';

	api.then(api.call('tick', () => tick()), (v) => ((V[0] = v), api.say('tick')));
	api.call('flushSync', () => flushSync());
	api.say('script');
</script>

{api.none((api.then(api.call('settled', () => settled()), (v) => ((V[0] = v), api.say('settled'))), api.call('flushSync', () => flushSync()), api.say('tag')))}
