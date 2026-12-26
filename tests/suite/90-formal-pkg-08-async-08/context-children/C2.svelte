<script>
	import { getContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	const x0 = api.ctx(0, getContext(0));
	setContext(1, 22);
	const x1 = await api.load(4);
	const x2 = api.ctx(0, getContext(0));
	const x3 = api.ctx(1, getContext(1));
</script>

