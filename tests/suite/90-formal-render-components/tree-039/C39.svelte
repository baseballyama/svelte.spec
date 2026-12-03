<script>
	import { onMount } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.2 0');
	});
	onMount(() => {
		console.log('run 2.2 1');
	});
	$effect(() => {
		console.log('run 2.2 2');
		return () => console.log('teardown 2.2 2 ' + (document.getElementById('m2.2') !== null));
	});
</script>

<i id="m2.2"></i>
