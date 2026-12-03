<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	$effect(() => {
		console.log('run 0.1.0.1 0');
		return () => console.log('teardown 0.1.0.1 0 ' + (document.getElementById('m0.1.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0.1 1');
		return () => console.log('teardown 0.1.0.1 1 ' + (document.getElementById('m0.1.0.1') !== null));
	});
	setContext('c', 9);
	onDestroy(() => console.log('teardown 0.1.0.1 3 ' + (document.getElementById('m0.1.0.1') !== null)));
</script>

<i id="m0.1.0.1"></i>
<C11 />
<C12 />
