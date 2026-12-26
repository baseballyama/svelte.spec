<script>
	import { getContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { api, alive } from './api.svelte.js';

	setContext(0, 1);
	api.say(1);
	const x0 = await api.load(0);
	const x1 = api.ctx(0, getContext(0));
	api.say(x0);
	const x2 = $derived(await api.load(1));
	api.say(x2);
	const x3 = await (async () => {
		const x5 = api.ctx(0, getContext(0));
		const x4 = await api.load(2);
		return { get v() { return x4; } };
	})();
	const x6 = api.ctx(0, getContext(0));
</script>

<p id="t0-0">{x0}</p>
{#if alive[1]}<C1 />{/if}
<p id="t0-2">{x2}</p>
{#if alive[2]}<C2 x2={x2} />{/if}
<p id="t0-4">{x3.v}</p>
