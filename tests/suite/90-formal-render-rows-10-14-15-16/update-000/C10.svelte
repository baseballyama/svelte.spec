<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('had 0.0.1.1.1.0 0 ' + hasContext('b'));
	setContext('c', 6);
	$effect.pre(() => {
		console.log('init 0.0.1.1.1.0 2');
	});
	onMount(() => {
		console.log('run 0.0.1.1.1.0 3');
		return () => console.log('teardown 0.0.1.1.1.0 3 ' + (document.getElementById('m0.0.1.1.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.1.1.0 4');
		return () => console.log('teardown 0.0.1.1.1.0 4 ' + (document.getElementById('m0.0.1.1.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.1.1.1.0 5 ' + (document.getElementById('m0.0.1.1.1.0') !== null)));
</script>

<i id="m0.0.1.1.1.0"></i>
