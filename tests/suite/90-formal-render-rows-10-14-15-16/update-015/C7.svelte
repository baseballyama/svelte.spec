<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	setContext('b', 2);
	console.log('keys 0.0.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.0.1.1 2');
	});
	console.log('got 0.0.0.1.1 3 ' + String(getContext('a')));
</script>

<i id="m0.0.0.1.1"></i>
