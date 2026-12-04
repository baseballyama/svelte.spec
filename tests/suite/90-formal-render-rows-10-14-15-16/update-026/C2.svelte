<script>
	import { getAllContexts, getContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0 0');
	});
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 0.0 2');
	console.log('got 0.0 3 ' + String(getContext('c')));
</script>

<i id="m0.0"></i>
