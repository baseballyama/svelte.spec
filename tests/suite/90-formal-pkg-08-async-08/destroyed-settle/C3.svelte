<script>
	import { api } from './api.svelte.js';

	api.say(30);
	const x0 = await (async () => {
		const x1 = await api.load(2);
		api.say(31);
		const x2 = await api.load(3);
		api.say(32);
		return { get v() { return x2; } };
	})();
	api.say(33);
</script>

<p id="t3-0">{x0.v}</p>
