<script>
	import { getAllContexts, hasContext } from 'svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	console.log('keys 0.1.0.2 0 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.1.0.2 1');
	});
	console.log('had 0.1.0.2 2 ' + hasContext('c'));
</script>

<i id="m0.1.0.2"></i>
<C18 />
<C19 />
