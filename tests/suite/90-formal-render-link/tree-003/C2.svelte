<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	import C3 from './C3.svelte';
	console.log('got 0.0.0 0 ' + String(getContext('b')));
	console.log('keys 0.0.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null)));
	onDestroy(() => console.log('teardown 0.0.0 4 ' + (document.getElementById('m0.0.0') !== null)));
</script>

<i id="m0.0.0"></i>
<C3 />
