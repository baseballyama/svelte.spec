<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.1.0.0.1 0 ' + (document.getElementById('m1.0.1.0.0.1') !== null)));
	onDestroy(() => console.log('teardown 1.0.1.0.0.1 1 ' + (document.getElementById('m1.0.1.0.0.1') !== null)));
</script>

<i id="m1.0.1.0.0.1"></i>
