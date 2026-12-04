<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0 0');
	});
	console.log('keys 0.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 7);
	console.log('got 0.1.0.0 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.1.0.0 4');
		return () => console.log('teardown 0.1.0.0 4 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
