<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = await io.load(s, 1);
	await io.load(s, 0);
	io.say(s, 'not reached');
</script>

gone
