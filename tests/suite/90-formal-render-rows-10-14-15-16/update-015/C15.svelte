<script>
	import { getContext, onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.1.2 0');
	});
	setContext('a', 6);
	console.log('got 0.1.0.1.2 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1.0.1.2 3');
		return () => console.log('teardown 0.1.0.1.2 3 ' + (document.getElementById('m0.1.0.1.2') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.1.2 4');
	});
	$effect(() => {
		console.log('run 0.1.0.1.2 5');
		return () => console.log('teardown 0.1.0.1.2 5 ' + (document.getElementById('m0.1.0.1.2') !== null));
	});
</script>

<i id="m0.1.0.1.2"></i>
