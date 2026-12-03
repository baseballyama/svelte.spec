<script>
	import { hasContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.0.0.0.1 0');
	});
	console.log('had 2.0.0.0.1 1 ' + hasContext('b'));
	onMount(() => {
		console.log('run 2.0.0.0.1 2');
	});
</script>

<i id="m2.0.0.0.1"></i>
