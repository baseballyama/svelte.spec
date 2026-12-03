<script>
	import { onMount } from 'svelte';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	onMount(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	onMount(() => {
		console.log('run 0 1');
	});
</script>

<i id="m0"></i>
<C2 />
<C5 />
