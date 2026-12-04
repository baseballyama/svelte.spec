<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.2.1.1 0');
	});
	console.log('got 0.2.1.1 1 ' + String(getContext('b')));
	console.log('got 0.2.1.1 2 ' + String(getContext('b')));
	setContext('b', 2);
	console.log('keys 0.2.1.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2.1.1"></i>
