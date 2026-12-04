<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('got 0.0.0.0.2 0 ' + String(getContext('a')));
	setContext('c', 8);
	console.log('keys 0.0.0.0.2 2 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 2);
	$effect(() => {
		console.log('run 0.0.0.0.2 4');
		return () => console.log('teardown 0.0.0.0.2 4 ' + (document.getElementById('m0.0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.0.2"></i>
