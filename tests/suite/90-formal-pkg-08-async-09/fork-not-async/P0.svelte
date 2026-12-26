<script>
	import { fork as forkInScript } from 'svelte';
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	io.say(s, 1);
	let x1 = forkInScript(() => {});
	io.say(s, 2);
</script>

a
