<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('got 0.0.1.0.0 0 ' + String(getContext('c')));
	setContext('b', 2);
	$effect(() => {
		console.log('run 0.0.1.0.0 2');
	});
	console.log('keys 0.0.1.0.0 3 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 6);
</script>

<i id="m0.0.1.0.0"></i>
