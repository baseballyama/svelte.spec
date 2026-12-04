<script>
	import { getContext, hasContext } from 'svelte';
	console.log('had 1.0.0.0.0 0 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 1.0.0.0.0 1');
	});
	console.log('got 1.0.0.0.0 2 ' + String(getContext('a')));
</script>

<i id="m1.0.0.0.0"></i>
