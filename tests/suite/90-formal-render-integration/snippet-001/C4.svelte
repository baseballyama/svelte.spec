<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 6);
	setContext('b', 3);
	setContext('a', 9);
</script>


