<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.1.1.1.2 0');
	});
	onMount(() => {
		console.log('run 1.1.1.1.2 1');
		return () => console.log('teardown 1.1.1.1.2 1 ' + (document.getElementById('m1.1.1.1.2') !== null));
	});
	$effect(() => {
		console.log('run 1.1.1.1.2 2');
		return () => console.log('teardown 1.1.1.1.2 2 ' + (document.getElementById('m1.1.1.1.2') !== null));
	});
</script>

<i id="m1.1.1.1.2"></i>
