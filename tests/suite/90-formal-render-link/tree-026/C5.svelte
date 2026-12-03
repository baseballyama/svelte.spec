<script>
	import { hasContext, onMount, setContext } from 'svelte';
	setContext('a', 9);
	onMount(() => {
		console.log('run 0.0.1.0 1');
	});
	setContext('b', 6);
	console.log('had 0.0.1.0 3 ' + hasContext('c'));
</script>

<i id="m0.0.1.0"></i>
