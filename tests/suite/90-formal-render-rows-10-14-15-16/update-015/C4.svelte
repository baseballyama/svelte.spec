<script>
	import { hasContext, onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.1.0.0 0');
	});
	setContext('c', 6);
	console.log('init 0.0.0.1.0.0 2');
	$effect.pre(() => {
		console.log('init 0.0.0.1.0.0 3');
	});
	console.log('had 0.0.0.1.0.0 4 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.0.0.1.0.0 5');
		return () => console.log('teardown 0.0.0.1.0.0 5 ' + (document.getElementById('m0.0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.0.1.0.0"></i>
