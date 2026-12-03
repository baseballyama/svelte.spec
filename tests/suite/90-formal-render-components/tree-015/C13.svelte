<script>
	import { hasContext, onMount } from 'svelte';
	onMount(() => {
		console.log('run 2.1.1.1.0 0');
	});
	console.log('had 2.1.1.1.0 1 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 2.1.1.1.0 2');
	});
	onMount(() => {
		console.log('run 2.1.1.1.0 3');
		return () => console.log('teardown 2.1.1.1.0 3 ' + (document.getElementById('m2.1.1.1.0') !== null));
	});
</script>

<i id="m2.1.1.1.0"></i>
