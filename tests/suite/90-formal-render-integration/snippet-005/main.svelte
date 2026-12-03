<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C1 from './C1.svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 3);
	setContext('b', 6);
	setContext('a', 2);
</script>

<C1 />
