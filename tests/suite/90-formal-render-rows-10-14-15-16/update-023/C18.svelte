<script>
	import { onMount } from 'svelte';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	onMount(() => {
		console.log('run 2.0.1 0');
		return () => console.log('teardown 2.0.1 0 ' + (document.getElementById('m2.0.1') !== null));
	});
</script>

<i id="m2.0.1"></i>
<C19 />
<C20 />
