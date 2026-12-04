<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	console.log('keys 0.0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 3);
	onMount(() => {
		console.log('run 0.0.0.1.0 2');
	});
</script>

<i id="m0.0.0.1.0"></i>
