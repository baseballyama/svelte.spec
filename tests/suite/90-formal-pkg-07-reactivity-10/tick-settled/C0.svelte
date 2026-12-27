<script>
	import { tick, settled } from 'svelte';
	import { V, api } from './api.js';

	api.then(api.call('tick', () => tick()), (v) => ((V[1] = v), api.say(V[1])));
</script>

{api.none(api.then(api.call('settled', () => settled()), (v) => ((V[2] = v), api.say(V[2]))))}
