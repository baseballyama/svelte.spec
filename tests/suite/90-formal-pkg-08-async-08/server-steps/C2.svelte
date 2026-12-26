<script>
	import { getContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	const x0 = api.ctx(0, getContext(0));
	const x1 = await api.load(4);
	const x2 = api.ctx(0, getContext(0));
</script>

<p id="t2-0">{x1}</p>
<p id="t2-1">{x2}</p>
