<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.2.1.1.1 0 ' + (document.getElementById('m0.2.1.1.1') !== null)));
	onDestroy(() => console.log('teardown 0.2.1.1.1 1 ' + (document.getElementById('m0.2.1.1.1') !== null)));
</script>

<i id="m0.2.1.1.1"></i>
