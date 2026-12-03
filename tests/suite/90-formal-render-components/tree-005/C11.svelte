<script>
	import { onMount } from 'svelte';
	import C12 from './C12.svelte';
	onMount(() => {
		console.log('run 1.1.0.1 0');
		return () => console.log('teardown 1.1.0.1 0 ' + (document.getElementById('m1.1.0.1') !== null));
	});
</script>

<i id="m1.1.0.1"></i>
<C12 />
