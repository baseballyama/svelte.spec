<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C3.0 got ' + show(getContext('a')));
	setContext('a', 8);
</script>


