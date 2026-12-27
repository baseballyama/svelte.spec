<script>
	import { tick, settled } from 'svelte';
	import { V, api } from './api.js';

	api.say('script');
	V[0] = await api.call('tick', () => tick());
	api.say(V[0]);
	V[1] = await api.call('settled', () => settled());
	api.say(V[1]);
</script>


