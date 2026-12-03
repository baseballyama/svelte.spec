<script>
	import { onMount, setContext } from 'svelte';
	import C9 from './C9.svelte';
	setContext('c', 8);
	onMount(() => {
		console.log('run 0.1.0.0 1');
		return () => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.1.0.0 2');
		return () => console.log('teardown 0.1.0.0 2 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
<C9 />
