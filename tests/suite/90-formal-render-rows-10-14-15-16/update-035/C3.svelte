<script>
	import { getContext, hasContext } from 'svelte';
	console.log('had 0.0.0.0 0 ' + hasContext('b'));
	$effect(() => {
		console.log('run 0.0.0.0 1');
	});
	console.log('got 0.0.0.0 2 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 0.0.0.0 3');
	});
</script>

<i id="m0.0.0.0"></i>
