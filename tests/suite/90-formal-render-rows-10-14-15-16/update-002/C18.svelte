<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.0.2 0 ' + (document.getElementById('m2.0.0.2') !== null)));
</script>

<i id="m2.0.0.2"></i>
