<script>
	import { getAllContexts, getContext } from 'svelte';
	import C2 from './C2.svelte';
	console.log('got 0 0 ' + String(getContext('b')));
	console.log('keys 0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0 2 ' + String(getContext('a')));
</script>

<i id="m0"></i>
<C2 />
