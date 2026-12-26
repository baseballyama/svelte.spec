<script>
	import { api } from './api.svelte.js';

	const x0 = await api.load(0);
	api.say(1);
</script>

<p id="t0-0">{x0}</p>
