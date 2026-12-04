<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('got 2.2.0.0 0 ' + String(getContext('c')));
	console.log('had 2.2.0.0 1 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 2.2.0.0 2');
	});
	onMount(() => {
		console.log('run 2.2.0.0 3');
		return () => console.log('teardown 2.2.0.0 3 ' + (document.getElementById('m2.2.0.0') !== null));
	});
</script>

<i id="m2.2.0.0"></i>
