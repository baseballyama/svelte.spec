<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	console.log('got 1.0 0 ' + String(getContext('b')));
	console.log('had 1.0 1 ' + hasContext('a'));
	console.log('got 1.0 2 ' + String(getContext('a')));
	setContext('c', 5);
	console.log('keys 1.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0"></i>
<C8 />
<C9 />
