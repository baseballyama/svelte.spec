<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><div class="c">t</div><b slot="x">t</b></Child>t<i>t</i><i class="probe"></i>

<style>
	b + section + i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
