<script>
	import { setContext } from 'svelte';
	setContext('a', 8);
	$effect(() => {
		console.log('run 0.0.1.0 1');
	});
</script>

<i id="m0.0.1.0"></i>
