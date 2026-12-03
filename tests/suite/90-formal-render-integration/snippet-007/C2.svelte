<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	setContext('a', 9);
	console.log('C2.1 had ' + hasContext('b'));
</script>


