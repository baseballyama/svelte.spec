<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C2.0 got ' + show(getContext('b')));
	setContext('b', 5);
</script>


