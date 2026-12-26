<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<p>{api.say(r, 3)}{api.last(fork(() => {}), 1)}</p>
