<script>
	import * as fns from './fns.svelte.js';
	import { api } from './api.svelte.js';

	api.say(10);
	fns.f3(api).catch(api.rejected);
	api.say(12);
</script>

