<script>
	import { onMount } from 'svelte';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run 0.1 0');
	});
	onMount(() => {
		console.log('run 0.1 1');
		return () => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null));
	});
</script>

<i id="m0.1"></i>
<C11 />
