<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('keys 1.0.1.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.0.1.1 1');
	onMount(() => {
		console.log('run 1.0.1.1 2');
		return () => console.log('teardown 1.0.1.1 2 ' + (document.getElementById('m1.0.1.1') !== null));
	});
	console.log('got 1.0.1.1 3 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.0.1.1 4');
		return () => console.log('teardown 1.0.1.1 4 ' + (document.getElementById('m1.0.1.1') !== null));
	});
</script>

<i id="m1.0.1.1"></i>
