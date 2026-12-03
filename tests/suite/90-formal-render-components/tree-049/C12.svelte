<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('got 1.0.1.1.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 1.0.1.1.0 1');
		return () => console.log('teardown 1.0.1.1.0 1 ' + (document.getElementById('m1.0.1.1.0') !== null));
	});
	console.log('keys 1.0.1.1.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m1.0.1.1.0"></i>
