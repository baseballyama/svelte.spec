<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C2 from './C2.svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 9);
</script>

<C2 />
