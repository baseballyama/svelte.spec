<script>
	import { tick } from 'svelte';
	import { V, api } from './api.js';

</script>

{api.none(V[0] = await api.call('tick', () => tick()), api.say(V[0]))}
