<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	console.log('init 0.0.0.0.0 0');
	onMount(() => {
		console.log('run 0.0.0.0.0 1');
	});
	console.log('init 0.0.0.0.0 2');
	console.log('had 0.0.0.0.0 3 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 0.0.0.0.0 4 ' + (document.getElementById('m0.0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0.0"></i>
