<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span class="c">t</span><Child>t<b slot="x">t</b></Child><i class="probe"></i>

<style>
	.c {
		> b {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
