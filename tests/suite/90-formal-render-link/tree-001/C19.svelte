<script>
	import { getContext, hasContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.0.2 0');
		return () => console.log('teardown 1.0.0.0.2 0 ' + (document.getElementById('m1.0.0.0.2') !== null));
	});
	console.log('got 1.0.0.0.2 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0.0.0.2 2');
	});
	console.log('had 1.0.0.0.2 3 ' + hasContext('a'));
	console.log('init 1.0.0.0.2 4');
	$effect(() => {
		console.log('run 1.0.0.0.2 5');
		return () => console.log('teardown 1.0.0.0.2 5 ' + (document.getElementById('m1.0.0.0.2') !== null));
	});
</script>

<i id="m1.0.0.0.2"></i>
