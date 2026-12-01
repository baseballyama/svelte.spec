<script>
	import Child from './Child.svelte';
</script>

<Child />
<Child>text<b slot="footer">f</b></Child>
<Child><svelte:fragment slot="named">n</svelte:fragment></Child>
