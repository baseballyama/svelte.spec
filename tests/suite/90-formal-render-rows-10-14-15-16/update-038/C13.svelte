<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	console.log('init 0.1.0.2.1.1 0');
	onMount(() => {
		console.log('run 0.1.0.2.1.1 1');
	});
	onMount(() => {
		console.log('run 0.1.0.2.1.1 2');
	});
	console.log('had 0.1.0.2.1.1 3 ' + hasContext('b'));
	onMount(() => {
		console.log('run 0.1.0.2.1.1 4');
		return () => console.log('teardown 0.1.0.2.1.1 4 ' + (document.getElementById('m0.1.0.2.1.1') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.0.2.1.1 5 ' + (document.getElementById('m0.1.0.2.1.1') !== null)));
</script>

<i id="m0.1.0.2.1.1"></i>
