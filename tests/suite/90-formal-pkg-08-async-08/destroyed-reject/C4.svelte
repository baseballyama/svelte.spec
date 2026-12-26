<script>
	import { api } from './api.svelte.js';

	const x0 = await api.load(3);
	api.say(41);
</script>

<p id="t4-0">{x0}</p>
