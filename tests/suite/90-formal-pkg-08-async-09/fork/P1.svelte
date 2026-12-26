<script>
	import { fork as forkInScript } from 'svelte';
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = await io.load(s, 0);
	forkInScript(() => {});
	io.say(s, 1);
</script>

a
