<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { api, alive } from './api.svelte.js';

	api.say(1);
	const x0 = 5;
	const x1 = await api.load(0);
	api.say(x1 + x0);
	const x2 = $derived(await api.load(1));
	api.say(x2);
	const x3 = await (async () => {
		api.say(2);
		const x9 = 7;
		return { get v() { return x9; } };
	})();
	api.say(x3.v);
</script>

<p id="t0-0">{x0}</p>
{#if alive[1]}<C1 />{/if}
<p id="t0-2">{x2}</p>
<p id="t0-3">{x1}</p>
{#if alive[2]}<C2 x3={x3.v} />{/if}
<p id="t0-5">{x3.v}</p>
