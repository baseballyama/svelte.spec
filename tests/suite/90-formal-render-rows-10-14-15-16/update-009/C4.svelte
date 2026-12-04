<script>
	import { getAllContexts, hasContext, onMount, setContext } from 'svelte';
	console.log('had 0.0.1 0 ' + hasContext('b'));
	console.log('keys 0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 0.0.1 2');
	});
	setContext('a', 9);
	onMount(() => {
		console.log('run 0.0.1 4');
	});
</script>

<i id="m0.0.1"></i>
