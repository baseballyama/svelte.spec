<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	console.log('got 0.1.1.0.1.1 0 ' + String(getContext('c')));
	console.log('keys 0.1.1.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.1.1.0.1.1 2');
		return () => console.log('teardown 0.1.1.0.1.1 2 ' + (document.getElementById('m0.1.1.0.1.1') !== null));
	});
	setContext('a', 2);
	console.log('got 0.1.1.0.1.1 4 ' + String(getContext('b')));
</script>

<i id="m0.1.1.0.1.1"></i>
