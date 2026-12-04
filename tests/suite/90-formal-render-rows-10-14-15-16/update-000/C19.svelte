<script>
	import { getContext, onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.1.2 0');
	});
	console.log('init 0.1.1.2 1');
	console.log('got 0.1.1.2 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1.1.2 3');
		return () => console.log('teardown 0.1.1.2 3 ' + (document.getElementById('m0.1.1.2') !== null));
	});
</script>

<i id="m0.1.1.2"></i>
