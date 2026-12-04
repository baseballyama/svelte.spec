<script>
	import { getAllContexts, getContext, hasContext, onMount } from 'svelte';
	console.log('had 0.2.0.0.0 0 ' + hasContext('c'));
	onMount(() => {
		console.log('run 0.2.0.0.0 1');
	});
	console.log('got 0.2.0.0.0 2 ' + String(getContext('a')));
	console.log('keys 0.2.0.0.0 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2.0.0.0"></i>
