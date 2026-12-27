<script>
	import Child from './Child.svelte';
</script>

<Child><!-- lone --></Child><Child><!-- lone --><b slot="x">x</b></Child><Child><!-- kept 1 -->c<!-- kept 2 --><b slot="x">x</b>d<!-- kept 3 --></Child><Child><b slot="x">x</b></Child>
