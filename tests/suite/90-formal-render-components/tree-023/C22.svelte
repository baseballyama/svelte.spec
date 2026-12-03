<script>
	import { getAllContexts, getContext } from 'svelte';
	$effect(() => {
		console.log('run 2.0.0.0 0');
		return () => console.log('teardown 2.0.0.0 0 ' + (document.getElementById('m2.0.0.0') !== null));
	});
	console.log('keys 2.0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.0.0.0 2 ' + String(getContext('b')));
	console.log('got 2.0.0.0 3 ' + String(getContext('a')));
</script>

<i id="m2.0.0.0"></i>
