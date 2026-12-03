<script>
	import { onMount, setContext } from 'svelte';
	import C12 from './C12.svelte';
	onMount(() => {
		console.log('run 0.2.0.0 0');
	});
	setContext('c', 1);
	$effect(() => {
		console.log('run 0.2.0.0 2');
	});
	onMount(() => {
		console.log('run 0.2.0.0 3');
	});
	onMount(() => {
		console.log('run 0.2.0.0 4');
		return () => console.log('teardown 0.2.0.0 4 ' + (document.getElementById('m0.2.0.0') !== null));
	});
</script>

<i id="m0.2.0.0"></i>
<C12 />
