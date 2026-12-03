<script>
	import { onMount, setContext } from 'svelte';
	import C3 from './C3.svelte';
	onMount(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	setContext('c', 7);
	$effect(() => {
		console.log('run 0.0 3');
	});
</script>

<i id="m0.0"></i>
<C3 />
