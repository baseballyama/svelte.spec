<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('got 0.1.0.2.1.2 0 ' + String(getContext('a')));
	console.log('got 0.1.0.2.1.2 1 ' + String(getContext('c')));
	console.log('keys 0.1.0.2.1.2 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.0.2.1.2 3');
		return () => console.log('teardown 0.1.0.2.1.2 3 ' + (document.getElementById('m0.1.0.2.1.2') !== null));
	});
</script>

<i id="m0.1.0.2.1.2"></i>
