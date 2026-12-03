<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 0 0');
	});
	$effect(() => {
		console.log('run 0 1');
		return () => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null));
	});
	onMount(() => {
		console.log('run 0 2');
		return () => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null));
	});
</script>

<i id="m0"></i>
