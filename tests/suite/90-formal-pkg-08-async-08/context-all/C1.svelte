<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	setContext(1, 12);
	const x0 = await api.load(2);
	const x1 = api.ctx(0, hasContext(0) ? getAllContexts().get(0) : undefined);
	const x2 = api.ctx(1, hasContext(1) ? getAllContexts().get(1) : undefined);
	const x3 = api.ctx(2, hasContext(2) ? getAllContexts().get(2) : undefined);
	const x4 = await (async () => {
		const x5 = api.ctx(1, hasContext(1) ? getAllContexts().get(1) : undefined);
		const x6 = await api.load(3);
	})();
	const x7 = api.ctx(0, hasContext(0) ? getAllContexts().get(0) : undefined);
</script>

