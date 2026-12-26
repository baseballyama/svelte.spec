<script>
	import { api } from './api.svelte.js';

	const x0 = await (async () => {
		const x1 = await api.load(2);
		api.say(31);
	})();
	api.say(32);
</script>

