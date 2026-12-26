<script>
	import { api } from './api.svelte.js';

	const x0 = await api.load(4);
	api.say(41);
	const x1 = await api.load(5);
	api.say(42);
</script>

<p id="t4-0">{x1}</p>
