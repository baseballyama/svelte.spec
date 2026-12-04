<script>
	import { onMount } from 'svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	console.log('init 0.2 0');
	onMount(() => {
		console.log('run 0.2 1');
		return () => console.log('teardown 0.2 1 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
<C16 />
<C17 />
