<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.1.1.0.1 0');
	});
	setContext('b', 6);
</script>

<i id="m1.1.1.0.1"></i>
