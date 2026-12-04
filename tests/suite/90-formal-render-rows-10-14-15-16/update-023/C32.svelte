<script>
	import { onDestroy } from 'svelte';
	import C33 from './C33.svelte';
	onDestroy(() => console.log('teardown 2.2.0.0 0 ' + (document.getElementById('m2.2.0.0') !== null)));
</script>

<i id="m2.2.0.0"></i>
<C33 />
