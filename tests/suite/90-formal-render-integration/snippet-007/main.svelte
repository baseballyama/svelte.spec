<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	import C1 from './C1.svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	console.log('C0.0 had ' + hasContext('a'));
	console.log('C0.1 got ' + show(getContext('b')));
</script>

<C1 />
