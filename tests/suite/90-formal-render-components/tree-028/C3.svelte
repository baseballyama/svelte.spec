<script>
	import { getAllContexts, hasContext, onMount, setContext } from 'svelte';
	console.log('keys 1.0 0 ' + [...getAllContexts().keys()].join(','));
	console.log('had 1.0 1 ' + hasContext('c'));
	console.log('keys 1.0 2 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 7);
	onMount(() => {
		console.log('run 1.0 4');
	});
</script>

<i id="m1.0"></i>
