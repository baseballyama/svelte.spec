<script>
	import { fork } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<p title={fork(() => {})}>{api.say(r, 4)}</p>
