<script>
	import { setContext } from 'svelte';
	setContext('c', 9);
	$effect(() => {
		console.log('run 1.1.0.0 1');
	});
</script>

<i id="m1.1.0.0"></i>
