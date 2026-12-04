<script>
	import { hasContext, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.2.0 0');
	});
	setContext('a', 8);
	console.log('had 0.0.0.2.0 2 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 0.0.0.2.0 3');
	});
</script>

<i id="m0.0.0.2.0"></i>
