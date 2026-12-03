<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import C4 from './C4.svelte';
	console.log('got 0.2 0 ' + String(getContext('c')));
	setContext('c', 6);
	console.log('keys 0.2 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2"></i>
<C4 />
