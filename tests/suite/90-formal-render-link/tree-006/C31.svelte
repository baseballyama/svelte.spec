<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.0.1.1 0 ' + (document.getElementById('m2.0.0.1.1') !== null)));
	onDestroy(() => console.log('teardown 2.0.0.1.1 1 ' + (document.getElementById('m2.0.0.1.1') !== null)));
</script>

<i id="m2.0.0.1.1"></i>
