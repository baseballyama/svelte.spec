<script>
	import { hasContext, onMount } from 'svelte';
	console.log('had 1.0.0.0 0 ' + hasContext('b'));
	console.log('init 1.0.0.0 1');
	onMount(() => {
		console.log('run 1.0.0.0 2');
		return () => console.log('teardown 1.0.0.0 2 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
