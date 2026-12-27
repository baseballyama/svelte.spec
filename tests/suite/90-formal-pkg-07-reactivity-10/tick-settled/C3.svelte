<script>
	import { settled } from 'svelte';
	import { V, api } from './api.js';

</script>

{api.none(V[0] = await api.call('settled', () => settled()), api.say(V[0]))}
