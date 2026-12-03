<script>
	import { onDestroy, onMount } from 'svelte';
	import C16 from './C16.svelte';
	onMount(() => {
		console.log('run 1.0 0');
	});
	onMount(() => {
		console.log('run 1.0 1');
	});
	onMount(() => {
		console.log('run 1.0 2');
		return () => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0 3');
		return () => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0 4');
		return () => console.log('teardown 1.0 4 ' + (document.getElementById('m1.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.0 5 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
<C16 />
