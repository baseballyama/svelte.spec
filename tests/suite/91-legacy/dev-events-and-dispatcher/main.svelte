<script>
	import Child from './Child.svelte';
</script>

<Child on:ping={(e) => console.log('ping', e.detail)} on:click={(e) => console.log('click', e.defaultPrevented)} />
