<script>
	import { getContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	const x0 = await api.load(1);
	const x1 = api.ctx(0, getContext(0));
	api.say(3);
</script>

