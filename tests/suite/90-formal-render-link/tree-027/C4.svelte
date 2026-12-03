<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2 0 ' + (document.getElementById('m2') !== null)));
	onDestroy(() => console.log('teardown 2 1 ' + (document.getElementById('m2') !== null)));
</script>

<i id="m2"></i>
