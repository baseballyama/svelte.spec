<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.0.1.1 0');
	});
	console.log('got 1.0.0.1.1 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.0.1.1 2');
		return () => console.log('teardown 1.0.0.1.1 2 ' + (document.getElementById('m1.0.0.1.1') !== null));
	});
	console.log('keys 1.0.0.1.1 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.1.1 4');
		return () => console.log('teardown 1.0.0.1.1 4 ' + (document.getElementById('m1.0.0.1.1') !== null));
	});
</script>

<i id="m1.0.0.1.1"></i>
