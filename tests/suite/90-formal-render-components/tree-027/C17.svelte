<script>
	import { onMount } from 'svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	onMount(() => {
		console.log('run 1.1.0.1 0');
		return () => console.log('teardown 1.1.0.1 0 ' + (document.getElementById('m1.1.0.1') !== null));
	});
</script>

<i id="m1.1.0.1"></i>
<C18 />
<C19 />
