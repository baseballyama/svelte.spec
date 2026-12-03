<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.0 0');
		return () => console.log('teardown 1.0.1.0 0 ' + (document.getElementById('m1.0.1.0') !== null));
	});
	console.log('init 1.0.1.0 1');
	console.log('got 1.0.1.0 2 ' + String(getContext('a')));
	console.log('keys 1.0.1.0 3 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 1.0.1.0 4');
	});
</script>

<i id="m1.0.1.0"></i>
