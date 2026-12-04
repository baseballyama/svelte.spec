<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.0.0 0 ' + (document.getElementById('m0.0.0.0') !== null)));
	onDestroy(() => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
