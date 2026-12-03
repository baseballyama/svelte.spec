<script>
	import { getAllContexts, hasContext } from 'svelte';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C8 from './C8.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	console.log('keys r 1 ' + [...getAllContexts().keys()].join(','));
	console.log('had r 2 ' + hasContext('a'));
</script>

<i id="mr"></i>
<C1 />
<C5 />
<C8 />
