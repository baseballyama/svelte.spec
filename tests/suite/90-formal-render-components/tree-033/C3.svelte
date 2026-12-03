<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.0.0 0');
	});
	console.log('got 0.0.0.0.0 1 ' + String(getContext('b')));
	console.log('got 0.0.0.0.0 2 ' + String(getContext('a')));
	console.log('keys 0.0.0.0.0 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.0.0.0 4');
		return () => console.log('teardown 0.0.0.0.0 4 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
