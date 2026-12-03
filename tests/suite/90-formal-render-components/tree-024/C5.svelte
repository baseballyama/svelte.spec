<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0.2 0');
	});
	setContext('c', 1);
	console.log('keys 0.0.0.0.2 2 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.0.0.2 3 ' + String(getContext('c')));
</script>

<i id="m0.0.0.0.2"></i>
