<script>
	import { onMount } from 'svelte';
	import C25 from './C25.svelte';
	onMount(() => {
		console.log('run 2.1.0.0 0');
		return () => console.log('teardown 2.1.0.0 0 ' + (document.getElementById('m2.1.0.0') !== null));
	});
</script>

<i id="m2.1.0.0"></i>
<C25 />
