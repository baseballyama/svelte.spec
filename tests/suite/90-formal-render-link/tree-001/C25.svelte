<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0.0.0 0');
	});
	setContext('b', 9);
	console.log('keys 2.1.0.0.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m2.1.0.0.0"></i>
