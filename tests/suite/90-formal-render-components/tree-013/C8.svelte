<script>
	import { onMount, setContext } from 'svelte';
	import C9 from './C9.svelte';
	$effect(() => {
		console.log('run 1.1.1 0');
	});
	setContext('b', 8);
	onMount(() => {
		console.log('run 1.1.1 2');
		return () => console.log('teardown 1.1.1 2 ' + (document.getElementById('m1.1.1') !== null));
	});
</script>

<i id="m1.1.1"></i>
<C9 />
