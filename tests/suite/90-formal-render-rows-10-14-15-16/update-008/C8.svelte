<script>
	import { getContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.1.1 0');
	});
	console.log('got 0.0.1.1 1 ' + String(getContext('a')));
</script>

<i id="m0.0.1.1"></i>
