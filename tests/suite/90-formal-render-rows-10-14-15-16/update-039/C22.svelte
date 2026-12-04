<script>
	import { onMount } from 'svelte';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	console.log('init 1.2 0');
	onMount(() => {
		console.log('run 1.2 1');
		return () => console.log('teardown 1.2 1 ' + (document.getElementById('m1.2') !== null));
	});
</script>

<i id="m1.2"></i>
<C23 />
<C24 />
