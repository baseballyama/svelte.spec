<script>
	import { onMount } from 'svelte';
	import C21 from './C21.svelte';
	onMount(() => {
		console.log('run 1.0.0 0');
		return () => console.log('teardown 1.0.0 0 ' + (document.getElementById('m1.0.0') !== null));
	});
</script>

<i id="m1.0.0"></i>
<C21 />
