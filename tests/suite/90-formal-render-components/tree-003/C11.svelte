<script>
	import { getContext } from 'svelte';
	console.log('got 0.0.1.0.1.2 0 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.0.1.0.1.2 1');
	});
</script>

<i id="m0.0.1.0.1.2"></i>
