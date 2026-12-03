<script>
	import { onMount } from 'svelte';
	import C7 from './C7.svelte';
	onMount(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
	$effect(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
<C7 />
