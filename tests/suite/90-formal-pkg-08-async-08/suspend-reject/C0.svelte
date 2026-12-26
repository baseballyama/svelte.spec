<script>
	import { api } from './api.svelte.js';

	api.say(1);
	const x0 = await api.load(0);
	api.say(2);
	const x1 = $derived(await api.load(1));
	api.say(3);
</script>

<p id="t0-0">{x0}</p>
<p id="t0-1">{x1}</p>
