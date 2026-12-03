<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	setContext('c', 1);
	console.log('keys 1.0.1.2.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1.0.1.2.0 2 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.1.2.0 3');
		return () => console.log('teardown 1.0.1.2.0 3 ' + (document.getElementById('m1.0.1.2.0') !== null));
	});
</script>

<i id="m1.0.1.2.0"></i>
