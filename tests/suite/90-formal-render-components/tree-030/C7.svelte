<script>
	import { getContext, hasContext, setContext } from 'svelte';
	console.log('got 0.0.0.1.1 0 ' + String(getContext('c')));
	console.log('got 0.0.0.1.1 1 ' + String(getContext('b')));
	console.log('had 0.0.0.1.1 2 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 0.0.0.1.1 3');
	});
	setContext('b', 9);
</script>

<i id="m0.0.0.1.1"></i>
