<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i class="c">t</i><Child><div class="c"><Child>t<i>t</i><b slot="x">t</b></Child></div><b slot="x">t</b><p>t</p></Child><i class="probe"></i>

<style>
	b ~ p {
		border-top-style: dotted;
	}
	b ~ .c {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
