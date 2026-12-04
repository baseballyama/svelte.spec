<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	console.log('keys 1.0.0.1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 8);
	$effect(() => {
		console.log('run 1.0.0.1.0.1 2');
		return () => console.log('teardown 1.0.0.1.0.1 2 ' + (document.getElementById('m1.0.0.1.0.1') !== null));
	});
	console.log('got 1.0.0.1.0.1 3 ' + String(getContext('a')));
	console.log('had 1.0.0.1.0.1 4 ' + hasContext('a'));
</script>

<i id="m1.0.0.1.0.1"></i>
