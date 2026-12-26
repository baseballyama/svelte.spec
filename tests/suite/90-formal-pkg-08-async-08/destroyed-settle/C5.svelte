<script>
	import { api } from './api.svelte.js';

	const x0 = await api.load(6);
	api.say(51);
</script>

<p id="t5-0">{x0}</p>
