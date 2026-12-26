<script>
	import * as fns from './fns.svelte.js';
	import { api } from './api.svelte.js';

	const x9 = await api.load(9);
	const x0 = await fns.f0(api);
	api.say(x0.v);
	fns.f2(api).catch(api.rejected);
	api.say(2);
</script>

<p id="t0-0">{x0.v}</p>
