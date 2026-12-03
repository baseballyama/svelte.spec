<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.0.1 0');
	});
	setContext('a', 7);
	$effect(() => {
		console.log('run 0.0.1.0.1 2');
	});
	$effect(() => {
		console.log('run 0.0.1.0.1 3');
	});
</script>

<i id="m0.0.1.0.1"></i>
