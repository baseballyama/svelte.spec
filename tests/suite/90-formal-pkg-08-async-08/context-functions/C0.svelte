<script>
	import { getContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	setContext(0, 7);
	(async () => {
		const x0 = api.ctx(0, getContext(0));
		const x1 = await api.load(0);
		const x2 = api.ctx(0, getContext(0));
		api.say(1);
	})().catch(api.rejected);
	const x3 = await api.load(1);
	(async () => {
		const x4 = api.ctx(0, getContext(0));
		api.say(2);
		const x5 = await api.load(2);
		const x6 = api.ctx(0, getContext(0));
		api.say(3);
	})().catch(api.rejected);
	const x7 = await (async () => {
		const x8 = api.ctx(0, getContext(0));
		const x9 = await api.load(3);
		const x11 = await api.load(4);
		api.say(4);
	})();
	const x10 = api.ctx(0, getContext(0));
	api.say(x10);
</script>

<p id="t0-0">{x10}</p>
