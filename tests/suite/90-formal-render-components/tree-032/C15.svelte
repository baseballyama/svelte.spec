<script>
	import { getContext } from 'svelte';
	console.log('got 0.2.1.0.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.2.1.0.0 1');
	});
</script>

<i id="m0.2.1.0.0"></i>
