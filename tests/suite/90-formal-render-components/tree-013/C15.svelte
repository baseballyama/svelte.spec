<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 2.1.0.0.0.2 0');
	});
	setContext('a', 8);
	$effect.pre(() => {
		console.log('init 2.1.0.0.0.2 2');
	});
</script>

<i id="m2.1.0.0.0.2"></i>
