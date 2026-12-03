<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.1.0.2.0 0 ' + (document.getElementById('m1.1.0.2.0') !== null)));
</script>

<i id="m1.1.0.2.0"></i>
