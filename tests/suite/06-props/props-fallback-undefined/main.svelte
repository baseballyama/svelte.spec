<script>
	import Child from './Child.svelte';
</script>

<Child />
<Child value={undefined} />
<Child value={null} />
<Child value={0} />
<Child value="" />
<Child value="given" />
