<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.0.0.0.1 0 ' + (document.getElementById('m0.1.0.0.0.1') !== null)));
</script>

<i id="m0.1.0.0.0.1"></i>
