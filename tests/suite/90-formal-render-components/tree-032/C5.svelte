<script>
	import { getAllContexts, getContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.0.0.1 0');
	});
	console.log('keys 0.0.1.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 0.0.1.0.0.1 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0.1.0.0.1 3');
		return () => console.log('teardown 0.0.1.0.0.1 3 ' + (document.getElementById('m0.0.1.0.0.1') !== null));
	});
</script>

<i id="m0.0.1.0.0.1"></i>
