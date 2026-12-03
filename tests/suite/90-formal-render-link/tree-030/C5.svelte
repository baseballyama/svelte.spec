<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 0.2.0.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.2.0.0 1');
		return () => console.log('teardown 0.2.0.0 1 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	console.log('got 0.2.0.0 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.2.0.0 3');
		return () => console.log('teardown 0.2.0.0 3 ' + (document.getElementById('m0.2.0.0') !== null));
	});
</script>

<i id="m0.2.0.0"></i>
