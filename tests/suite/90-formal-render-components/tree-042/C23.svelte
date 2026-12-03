<script>
	import { onDestroy } from 'svelte';
	console.log('init 2.0.0 0');
	onDestroy(() => console.log('teardown 2.0.0 1 ' + (document.getElementById('m2.0.0') !== null)));
</script>

<i id="m2.0.0"></i>
