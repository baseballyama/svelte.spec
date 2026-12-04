<script>
	import { getContext, hasContext, onMount, setContext } from 'svelte';
	setContext('a', 7);
	console.log('got 0.0.1.0.0 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.1.0.0 2');
	});
	onMount(() => {
		console.log('run 0.0.1.0.0 3');
	});
	console.log('had 0.0.1.0.0 4 ' + hasContext('a'));
	$effect(() => {
		console.log('run 0.0.1.0.0 5');
		return () => console.log('teardown 0.0.1.0.0 5 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0"></i>
