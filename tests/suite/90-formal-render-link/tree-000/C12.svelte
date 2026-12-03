<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.0 0');
	});
	setContext('a', 7);
	console.log('got 1.0.0.0 2 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.0.0 3');
	});
	console.log('keys 1.0.0.0 4 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.0.0 5');
		return () => console.log('teardown 1.0.0.0 5 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
