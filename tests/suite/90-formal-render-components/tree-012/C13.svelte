<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('got 0.1.0.0 0 ' + String(getContext('b')));
	console.log('got 0.1.0.0 1 ' + String(getContext('c')));
	console.log('keys 0.1.0.0 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.0.0 3');
		return () => console.log('teardown 0.1.0.0 3 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
