<script>
	import { onDestroy, onMount } from 'svelte';
	import C6 from './C6.svelte';
	onDestroy(() => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null)));
	onMount(() => {
		console.log('run 1.1 1');
		return () => console.log('teardown 1.1 1 ' + (document.getElementById('m1.1') !== null));
	});
</script>

<i id="m1.1"></i>
<C6 />
