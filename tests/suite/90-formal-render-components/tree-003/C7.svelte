<script>
	import { getContext, hasContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.0.0.0 0');
	});
	$effect.pre(() => {
		console.log('init 0.0.1.0.0.0 1');
	});
	console.log('got 0.0.1.0.0.0 2 ' + String(getContext('c')));
	console.log('had 0.0.1.0.0.0 3 ' + hasContext('a'));
	$effect(() => {
		console.log('run 0.0.1.0.0.0 4');
		return () => console.log('teardown 0.0.1.0.0.0 4 ' + (document.getElementById('m0.0.1.0.0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0.1.0.0.0 5');
		return () => console.log('teardown 0.0.1.0.0.0 5 ' + (document.getElementById('m0.0.1.0.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0.0"></i>
