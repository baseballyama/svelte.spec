<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	io.say(s, 1);
	let x1 = await io.load(s, 2);
	io.say(s, 2);
</script>

<p>static{x0}</p>
