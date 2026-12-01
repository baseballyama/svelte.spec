<script>
	import Child from './Child.svelte';
</script>

<Child a="1" on:x={() => {}}>content<span slot="s">s</span></Child>
