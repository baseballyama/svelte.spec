<script>
	import { hasContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.2.1.2.0.1 0');
	});
	console.log('had 0.2.1.2.0.1 1 ' + hasContext('b'));
	console.log('had 0.2.1.2.0.1 2 ' + hasContext('c'));
	console.log('had 0.2.1.2.0.1 3 ' + hasContext('c'));
	$effect(() => {
		console.log('run 0.2.1.2.0.1 4');
	});
	onMount(() => {
		console.log('run 0.2.1.2.0.1 5');
		return () => console.log('teardown 0.2.1.2.0.1 5 ' + (document.getElementById('m0.2.1.2.0.1') !== null));
	});
</script>

<i id="m0.2.1.2.0.1"></i>
