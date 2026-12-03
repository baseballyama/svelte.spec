<script>
	import { onMount, setContext } from 'svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	onMount(() => {
		console.log('run 1.0.1.2 0');
	});
	onMount(() => {
		console.log('run 1.0.1.2 1');
		return () => console.log('teardown 1.0.1.2 1 ' + (document.getElementById('m1.0.1.2') !== null));
	});
	$effect(() => {
		console.log('run 1.0.1.2 2');
	});
	setContext('c', 3);
	onMount(() => {
		console.log('run 1.0.1.2 4');
		return () => console.log('teardown 1.0.1.2 4 ' + (document.getElementById('m1.0.1.2') !== null));
	});
</script>

<i id="m1.0.1.2"></i>
<C16 />
<C17 />
