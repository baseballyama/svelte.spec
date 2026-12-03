<script>
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 1.0.0 0 ' + (document.getElementById('m1.0.0') !== null)));
</script>

<i id="m1.0.0"></i>
