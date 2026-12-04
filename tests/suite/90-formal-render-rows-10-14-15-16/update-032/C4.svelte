<script>
	import { getContext, hasContext, onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.0.1 0');
	});
	console.log('had 0.0.0.0.1 1 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.0.0.0.1 2');
	});
	console.log('got 0.0.0.0.1 3 ' + String(getContext('a')));
	setContext('b', 5);
	onMount(() => {
		console.log('run 0.0.0.0.1 5');
		return () => console.log('teardown 0.0.0.0.1 5 ' + (document.getElementById('m0.0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.0.1"></i>
