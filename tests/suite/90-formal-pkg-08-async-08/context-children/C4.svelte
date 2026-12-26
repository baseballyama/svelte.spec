<script>
	import { getContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	const x0 = await api.load(5);
	const x1 = api.ctx(0, getContext(0));
	const x2 = api.ctx(1, getContext(1));
</script>

