<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	console.log('got 0.0.2.0.2 0 ' + String(getContext('c')));
	setContext('b', 7);
	console.log('keys 0.0.2.0.2 2 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.2.0.2 3');
		return () => console.log('teardown 0.0.2.0.2 3 ' + (document.getElementById('m0.0.2.0.2') !== null));
	});
</script>

<i id="m0.0.2.0.2"></i>
