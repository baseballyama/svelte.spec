<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('had 0.1.0.0.1 0 ' + hasContext('a'));
	$effect(() => {
		console.log('run 0.1.0.0.1 1');
	});
	console.log('init 0.1.0.0.1 2');
	setContext('b', 9);
	onMount(() => {
		console.log('run 0.1.0.0.1 4');
		return () => console.log('teardown 0.1.0.0.1 4 ' + (document.getElementById('m0.1.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.0.1 5');
		return () => console.log('teardown 0.1.0.0.1 5 ' + (document.getElementById('m0.1.0.0.1') !== null));
	});
</script>

<i id="m0.1.0.0.1"></i>
