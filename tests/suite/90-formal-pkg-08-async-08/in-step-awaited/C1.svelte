<script>
	import * as fns from './fns.svelte.js';
	import { api } from './api.svelte.js';

	const x0 = await fns.f0(api);
	api.say(x0.v);
</script>

<p id="t1-0">{x0.v}</p>
