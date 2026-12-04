<script>
	import { onMount } from 'svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	$effect(() => {
		console.log('run 0.1.0.1 0');
	});
	onMount(() => {
		console.log('run 0.1.0.1 1');
		return () => console.log('teardown 0.1.0.1 1 ' + (document.getElementById('m0.1.0.1') !== null));
	});
</script>

<i id="m0.1.0.1"></i>
<C12 />
<C13 />
