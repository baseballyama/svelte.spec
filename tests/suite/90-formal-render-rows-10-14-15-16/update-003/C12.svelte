<script>
	import { getContext } from 'svelte';
	console.log('got 1 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1 1');
	});
</script>

<i id="m1"></i>
