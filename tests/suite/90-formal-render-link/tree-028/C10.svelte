<script>
	import { onMount } from 'svelte';
	import C11 from './C11.svelte';
	onMount(() => {
		console.log('run 1.1.0.2 0');
	});
	onMount(() => {
		console.log('run 1.1.0.2 1');
		return () => console.log('teardown 1.1.0.2 1 ' + (document.getElementById('m1.1.0.2') !== null));
	});
</script>

<i id="m1.1.0.2"></i>
<C11 />
