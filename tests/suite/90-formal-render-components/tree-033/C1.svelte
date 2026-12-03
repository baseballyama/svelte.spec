<script>
	import { onMount } from 'svelte';
	import C2 from './C2.svelte';
	onMount(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2 />
