<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('had 2.0.0.2 0 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 2.0.0.2 1');
	});
	onMount(() => {
		console.log('run 2.0.0.2 2');
		return () => console.log('teardown 2.0.0.2 2 ' + (document.getElementById('m2.0.0.2') !== null));
	});
	console.log('got 2.0.0.2 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.0.0.2 4');
	});
	onMount(() => {
		console.log('run 2.0.0.2 5');
		return () => console.log('teardown 2.0.0.2 5 ' + (document.getElementById('m2.0.0.2') !== null));
	});
</script>

<i id="m2.0.0.2"></i>
