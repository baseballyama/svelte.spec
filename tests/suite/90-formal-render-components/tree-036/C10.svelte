<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.2 0 ' + (document.getElementById('m1.2') !== null)));
</script>

<i id="m1.2"></i>
