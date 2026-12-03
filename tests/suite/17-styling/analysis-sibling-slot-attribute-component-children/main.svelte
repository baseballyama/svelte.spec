<script>
	import Child from './Child.svelte';
</script>

<Child><div class="b"></div><b slot="x">t</b></Child><p>p</p>

<style>
	.b + p { color: red; }
</style>
