<script>
	import { onDestroy } from 'svelte';
	import C8 from './C8.svelte';
	onDestroy(() => console.log('teardown 2 0 ' + (document.getElementById('m2') !== null)));
</script>

<i id="m2"></i>
<C8 />
