<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 8);
	setContext('b', 5);
	setContext('b', 2);
</script>


