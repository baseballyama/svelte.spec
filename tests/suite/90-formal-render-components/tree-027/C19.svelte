<script>
	import { hasContext, onMount, setContext } from 'svelte';
	setContext('c', 5);
	console.log('had 1.1.0.1.1 1 ' + hasContext('c'));
	onMount(() => {
		console.log('run 1.1.0.1.1 2');
	});
</script>

<i id="m1.1.0.1.1"></i>
