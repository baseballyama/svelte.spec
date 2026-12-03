<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('keys 0.0.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.0.1.1 1 ' + String(getContext('a')));
	setContext('c', 5);
	$effect(() => {
		console.log('run 0.0.0.1.1 3');
		return () => console.log('teardown 0.0.0.1.1 3 ' + (document.getElementById('m0.0.0.1.1') !== null));
	});
</script>

<i id="m0.0.0.1.1"></i>
