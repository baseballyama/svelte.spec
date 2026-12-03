<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.1.0.0.0 0 ' + (document.getElementById('m2.1.0.0.0') !== null)));
</script>

<i id="m2.1.0.0.0"></i>
