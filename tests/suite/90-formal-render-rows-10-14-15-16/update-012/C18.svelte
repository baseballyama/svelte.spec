<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.0.1 0');
	});
	setContext('c', 8);
	setContext('b', 8);
</script>

<i id="m0.1.0.0.1"></i>
