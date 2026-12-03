<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C5.0 had ' + hasContext('b'));
	console.log('C5.1 got ' + show(getContext('a')));
	console.log('C5.2 had ' + hasContext('b'));
</script>


