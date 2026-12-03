<script>
	import { getAllContexts, getContext } from 'svelte';
	console.log('keys 1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.1 1 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.0.1 2');
		return () => console.log('teardown 1.0.1 2 ' + (document.getElementById('m1.0.1') !== null));
	});
</script>

<i id="m1.0.1"></i>
