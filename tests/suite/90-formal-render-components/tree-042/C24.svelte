<script>
	import { onMount } from 'svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	onMount(() => {
		console.log('run 2.0.1 0');
		return () => console.log('teardown 2.0.1 0 ' + (document.getElementById('m2.0.1') !== null));
	});
</script>

<i id="m2.0.1"></i>
<C25 />
<C26 />
