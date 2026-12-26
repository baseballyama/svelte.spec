<script>
	import { getContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	const x0 = api.ctx(0, getContext(0));
	setContext(0, 11);
	const x1 = await api.load(3);
	const x2 = api.ctx(0, getContext(0));
	api.say(x2);
</script>

<p id="t1-0">{x1}</p>
