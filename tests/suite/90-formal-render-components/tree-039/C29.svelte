<script>
	import { getContext, hasContext } from 'svelte';
	console.log('got 2.0.1.0.1.0 0 ' + String(getContext('b')));
	console.log('had 2.0.1.0.1.0 1 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 2.0.1.0.1.0 2');
	});
</script>

<i id="m2.0.1.0.1.0"></i>
