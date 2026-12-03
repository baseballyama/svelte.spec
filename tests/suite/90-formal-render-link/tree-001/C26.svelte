<script>
	import { getAllContexts, getContext } from 'svelte';
	import C27 from './C27.svelte';
	console.log('got 2.1.0.1 0 ' + String(getContext('b')));
	console.log('keys 2.1.0.1 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.1.0.1"></i>
<C27 />
