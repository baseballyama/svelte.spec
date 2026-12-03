<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	setContext('c', 5);
	console.log('keys 0.0.2.0 1 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 1);
	setContext('c', 3);
	onMount(() => {
		console.log('run 0.0.2.0 4');
	});
</script>

<i id="m0.0.2.0"></i>
