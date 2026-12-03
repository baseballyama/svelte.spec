<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('b', 7);
	console.log('C7.1 had ' + hasContext('a'));
</script>


