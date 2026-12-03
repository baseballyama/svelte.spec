<script>
	import { hasContext, onMount } from 'svelte';
	console.log('had 0.0.1.1.2 0 ' + hasContext('b'));
	console.log('had 0.0.1.1.2 1 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.0.1.1.2 2');
	});
</script>

<i id="m0.0.1.1.2"></i>
