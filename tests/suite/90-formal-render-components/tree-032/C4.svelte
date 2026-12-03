<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('had 0.0.1.0.0.0 0 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.0.1.0.0.0 1');
		return () => console.log('teardown 0.0.1.0.0.0 1 ' + (document.getElementById('m0.0.1.0.0.0') !== null));
	});
	console.log('got 0.0.1.0.0.0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.1.0.0.0 3');
	});
	onMount(() => {
		console.log('run 0.0.1.0.0.0 4');
		return () => console.log('teardown 0.0.1.0.0.0 4 ' + (document.getElementById('m0.0.1.0.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0.0"></i>
