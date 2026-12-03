<script>
	import { getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.1 0');
	});
	setContext('a', 2);
	console.log('got 0.0.1.1 2 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.0.1.1 3');
	});
</script>

<i id="m0.0.1.1"></i>
