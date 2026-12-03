<script>
	import { onMount } from 'svelte';
	import C10 from './C10.svelte';
	onMount(() => {
		console.log('run 2 0');
		return () => console.log('teardown 2 0 ' + (document.getElementById('m2') !== null));
	});
	console.log('init 2 1');
</script>

<i id="m2"></i>
<C10 />
