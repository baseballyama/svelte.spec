<script>
	import { hasContext, onMount, setContext } from 'svelte';
	setContext('b', 8);
	console.log('had 0.0.0.1 1 ' + hasContext('a'));
	console.log('init 0.0.0.1 2');
	onMount(() => {
		console.log('run 0.0.0.1 3');
	});
	console.log('had 0.0.0.1 4 ' + hasContext('c'));
</script>

<i id="m0.0.0.1"></i>
