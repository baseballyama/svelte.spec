<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	io.say(s, x0);
</script>

<p>{(await api.load(r, 0))}</p>
