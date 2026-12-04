<script>
	import { getContext, hasContext } from 'svelte';
	console.log('had 2.1.0.1 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 2.1.0.1 1');
	});
	console.log('got 2.1.0.1 2 ' + String(getContext('b')));
</script>

<i id="m2.1.0.1"></i>
