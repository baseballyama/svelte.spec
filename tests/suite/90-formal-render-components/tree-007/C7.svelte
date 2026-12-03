<script>
	import { getContext, setContext } from 'svelte';
	setContext('c', 1);
	$effect(() => {
		console.log('run 0.1.0 1');
	});
	console.log('got 0.1.0 2 ' + String(getContext('c')));
</script>

<i id="m0.1.0"></i>
