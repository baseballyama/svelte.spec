<script>
	import { fork as forkInScript } from 'svelte';
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	forkInScript(() => {});
	io.say(s, 1);
</script>

a
