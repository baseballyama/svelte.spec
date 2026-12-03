<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.2.0.0 0');
		return () => console.log('teardown 0.1.2.0.0 0 ' + (document.getElementById('m0.1.2.0.0') !== null));
	});
	console.log('keys 0.1.2.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.1.2.0.0 2 ' + hasContext('a'));
	console.log('got 0.1.2.0.0 3 ' + String(getContext('b')));
	console.log('had 0.1.2.0.0 4 ' + hasContext('b'));
	$effect(() => {
		console.log('run 0.1.2.0.0 5');
		return () => console.log('teardown 0.1.2.0.0 5 ' + (document.getElementById('m0.1.2.0.0') !== null));
	});
</script>

<i id="m0.1.2.0.0"></i>
