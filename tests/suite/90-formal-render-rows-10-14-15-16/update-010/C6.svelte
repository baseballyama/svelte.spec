<script>
	import { onMount, setContext } from 'svelte';
	import C7 from './C7.svelte';
	onMount(() => {
		console.log('run 0.1.0 0');
		return () => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null));
	});
	setContext('c', 6);
	setContext('a', 8);
	setContext('a', 7);
	$effect(() => {
		console.log('run 0.1.0 4');
		return () => console.log('teardown 0.1.0 4 ' + (document.getElementById('m0.1.0') !== null));
	});
</script>

<i id="m0.1.0"></i>
<C7 />
