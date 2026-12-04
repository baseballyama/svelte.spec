<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.1.0.0 0');
	});
	setContext('a', 6);
	$effect(() => {
		console.log('run 0.1.1.0.0 2');
	});
</script>

<i id="m0.1.1.0.0"></i>
