<script>
	import { hasContext, onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.1.0.1.1 0');
	});
	setContext('a', 6);
	console.log('had 2.0.1.0.1.1 2 ' + hasContext('a'));
	onMount(() => {
		console.log('run 2.0.1.0.1.1 3');
		return () => console.log('teardown 2.0.1.0.1.1 3 ' + (document.getElementById('m2.0.1.0.1.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 2.0.1.0.1.1 4');
	});
	onMount(() => {
		console.log('run 2.0.1.0.1.1 5');
		return () => console.log('teardown 2.0.1.0.1.1 5 ' + (document.getElementById('m2.0.1.0.1.1') !== null));
	});
</script>

<i id="m2.0.1.0.1.1"></i>
