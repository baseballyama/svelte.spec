<script>
	import { onMount } from 'svelte';
	import C4 from './C4.svelte';
	onMount(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
	console.log('init 1.0 2');
	onMount(() => {
		console.log('run 1.0 3');
		return () => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
<C4 />
