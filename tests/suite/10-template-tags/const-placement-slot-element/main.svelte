<script>
	import Child from './Child.svelte';
</script>

<Child>
	<div slot="named">
		{@const a = 1}
		{a}
	</div>
</Child>
