<script>
	import { api } from './api.svelte.js';

	api.say(10);
	const x0 = await api.load(2);
	api.say(x0);
	const x1 = await (async () => {
		const x5 = await api.load(3);
		api.say(x5);
		const x6 = await api.load(4);
		const x7 = x5 + x6;
		return { get v() { return x7; } };
	})();
	api.say(x1.v);
</script>

<p id="t1-0">{x1.v}</p>
<p id="t1-1">{x0}</p>
