<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	console.log('got 0.0 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.0 1');
	});
	console.log('init 0.0 2');
	onMount(() => {
		console.log('run 0.0 3');
	});
	console.log('keys 0.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0"></i>
