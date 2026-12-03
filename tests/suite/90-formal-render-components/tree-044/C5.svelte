<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	setContext('a', 4);
	console.log('keys 0.0.1.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 0.0.1.0 2');
	});
</script>

<i id="m0.0.1.0"></i>
