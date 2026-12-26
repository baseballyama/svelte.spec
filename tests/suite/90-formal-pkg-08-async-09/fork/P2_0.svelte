<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
</script>

<p>{api.last(api.say(r, 2), api.last(fork(() => {}), 1))}</p>
