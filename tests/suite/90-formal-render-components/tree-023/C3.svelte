<script>
	import { getContext, hasContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.0.0 0');
	});
	console.log('got 0.0.0.0.0 1 ' + String(getContext('a')));
	console.log('had 0.0.0.0.0 2 ' + hasContext('a'));
	console.log('had 0.0.0.0.0 3 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 0.0.0.0.0 4');
	});
	onMount(() => {
		console.log('run 0.0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0.0 5 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
