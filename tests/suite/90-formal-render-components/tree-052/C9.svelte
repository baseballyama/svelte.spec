<script>
	import { getContext } from 'svelte';
	console.log('got 0.0.1.2 0 ' + String(getContext('b')));
	console.log('got 0.0.1.2 1 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 0.0.1.2 2');
	});
</script>

<i id="m0.0.1.2"></i>
