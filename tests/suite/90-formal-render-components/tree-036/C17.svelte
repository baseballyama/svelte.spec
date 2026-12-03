<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	console.log('got 2.0.1.0.0 0 ' + String(getContext('c')));
	console.log('keys 2.0.1.0.0 1 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 7);
	onMount(() => {
		console.log('run 2.0.1.0.0 3');
		return () => console.log('teardown 2.0.1.0.0 3 ' + (document.getElementById('m2.0.1.0.0') !== null));
	});
</script>

<i id="m2.0.1.0.0"></i>
