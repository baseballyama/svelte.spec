<script>
	import { getContext, setContext } from 'svelte';
	import { api } from './api.svelte.js';

	const x0 = api.ctx(0, getContext(0));
	const x1 = api.ctx(1, getContext(1));
</script>

<p id="t3-0">{x1}</p>
