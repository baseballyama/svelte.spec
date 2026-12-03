<script>
	import { getAllContexts, getContext } from 'svelte';
	import C2 from './C2.svelte';
	console.log('got 0.0 0 ' + String(getContext('c')));
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0"></i>
<C2 />
