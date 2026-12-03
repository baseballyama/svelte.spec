<script>
	import { getContext, onMount, setContext } from 'svelte';
	setContext('b', 7);
	$effect.pre(() => {
		console.log('init 0.0.0.2 1');
	});
	$effect(() => {
		console.log('run 0.0.0.2 2');
		return () => console.log('teardown 0.0.0.2 2 ' + (document.getElementById('m0.0.0.2') !== null));
	});
	console.log('got 0.0.0.2 3 ' + String(getContext('c')));
	setContext('b', 5);
	onMount(() => {
		console.log('run 0.0.0.2 5');
		return () => console.log('teardown 0.0.0.2 5 ' + (document.getElementById('m0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.2"></i>
