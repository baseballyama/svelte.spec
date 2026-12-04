<script>
	import { onDestroy, onMount } from 'svelte';
	import C50 from './C50.svelte';
	onDestroy(() => console.log('teardown 2 0 ' + (document.getElementById('m2') !== null)));
	onMount(() => {
		console.log('run 2 1');
		return () => console.log('teardown 2 1 ' + (document.getElementById('m2') !== null));
	});
	onMount(() => {
		console.log('run 2 2');
	});
</script>

<i id="m2"></i>
<C50 />
