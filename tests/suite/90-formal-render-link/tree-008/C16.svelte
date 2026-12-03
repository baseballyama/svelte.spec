<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	console.log('keys 1.0.1.0.0.0 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.0.1.0.0.0 1');
	});
	setContext('a', 5);
	console.log('got 1.0.1.0.0.0 3 ' + String(getContext('b')));
</script>

<i id="m1.0.1.0.0.0"></i>
