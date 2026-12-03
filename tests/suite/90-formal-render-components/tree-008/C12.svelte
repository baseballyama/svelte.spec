<script>
	import { onMount } from 'svelte';
	import C13 from './C13.svelte';
	$effect(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0 1');
	});
	$effect(() => {
		console.log('run 1.0 2');
		return () => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0 3');
		return () => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
<C13 />
