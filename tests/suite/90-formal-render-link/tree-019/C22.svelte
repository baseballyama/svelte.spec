<script>
	import { getContext, hasContext } from 'svelte';
	console.log('got 1.2.0.2.1 0 ' + String(getContext('a')));
	console.log('got 1.2.0.2.1 1 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.2.0.2.1 2');
	});
	console.log('had 1.2.0.2.1 3 ' + hasContext('b'));
	console.log('init 1.2.0.2.1 4');
</script>

<i id="m1.2.0.2.1"></i>
