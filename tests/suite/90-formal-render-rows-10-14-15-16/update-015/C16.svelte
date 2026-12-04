<script>
	import { onDestroy, onMount } from 'svelte';
	import C17 from './C17.svelte';
	onDestroy(() => console.log('teardown 0.2 0 ' + (document.getElementById('m0.2') !== null)));
	onDestroy(() => console.log('teardown 0.2 1 ' + (document.getElementById('m0.2') !== null)));
	onMount(() => {
		console.log('run 0.2 2');
		return () => console.log('teardown 0.2 2 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
<C17 />
