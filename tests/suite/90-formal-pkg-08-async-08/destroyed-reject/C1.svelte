<script>
	import { api } from './api.svelte.js';

	const x0 = await api.load(0);
	api.say(11);
</script>

