<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.1.1 0');
	});
	$effect.pre(() => {
		console.log('init 2.0.1.1 1');
	});
	$effect.pre(() => {
		console.log('init 2.0.1.1 2');
	});
	setContext('b', 3);
	setContext('a', 7);
</script>

<i id="m2.0.1.1"></i>
