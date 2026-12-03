<script>
	import { onDestroy, onMount } from 'svelte';
	import C3 from './C3.svelte';
	onDestroy(() => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.0 1');
		return () => console.log('teardown 0.0.0 1 ' + (document.getElementById('m0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
</script>

<i id="m0.0.0"></i>
<C3 />
