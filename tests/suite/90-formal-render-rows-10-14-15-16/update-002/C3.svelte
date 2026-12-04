<script>
	import { onDestroy } from 'svelte';
	import C4 from './C4.svelte';
	onDestroy(() => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null)));
</script>

<i id="m1.1"></i>
<C4 />
