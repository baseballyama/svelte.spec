<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('keys 1.0.1.0.0.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.1.0.0.2 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.1.0.0.2 2');
	});
	onMount(() => {
		console.log('run 1.0.1.0.0.2 3');
		return () => console.log('teardown 1.0.1.0.0.2 3 ' + (document.getElementById('m1.0.1.0.0.2') !== null));
	});
</script>

<i id="m1.0.1.0.0.2"></i>
