<script>
	import { getAllContexts, getContext } from 'svelte';
	$effect(() => {
		console.log('run 2.0.1.1.1 0');
		return () => console.log('teardown 2.0.1.1.1 0 ' + (document.getElementById('m2.0.1.1.1') !== null));
	});
	console.log('keys 2.0.1.1.1 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.0.1.1.1 2');
		return () => console.log('teardown 2.0.1.1.1 2 ' + (document.getElementById('m2.0.1.1.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 2.0.1.1.1 3');
	});
	console.log('got 2.0.1.1.1 4 ' + String(getContext('a')));
</script>

<i id="m2.0.1.1.1"></i>
