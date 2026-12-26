<script>
	import { api } from './api.svelte.js';

	api.say(20);
	const x0 = $derived(await api.load(1));
	api.say(21);
</script>

<p id="t2-0">{x0}</p>
