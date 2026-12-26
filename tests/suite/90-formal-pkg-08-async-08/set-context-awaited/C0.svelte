<script>
	import * as fns from './fns.svelte.js';
	import { api } from './api.svelte.js';

	const x0 = await api.load(0);
	const x1 = await fns.f0(api);
	api.say(3);
</script>

<p id="t0-0">{x0}</p>
