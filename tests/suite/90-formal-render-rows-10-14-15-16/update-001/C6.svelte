<script>
	import { getAllContexts, hasContext, onMount, setContext } from 'svelte';
	setContext('a', 5);
	console.log('keys 0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.0.1 2');
	});
	console.log('had 0.0.1 3 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.0.1 4');
	});
</script>

<i id="m0.0.1"></i>
