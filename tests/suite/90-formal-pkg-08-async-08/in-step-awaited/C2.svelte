<script>
	import { api } from './api.svelte.js';

	const x0 = $derived(await api.load(1, api.s[0]));
	api.say(x0);
</script>

<p id="t2-0">{x0}</p>
