<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>tt<b slot="x">t</b></Child><span>t</span><span>t</span><p>t</p><i class="probe"></i>

<style>
	b ~ span {
		border-top-style: dotted;
	}
	span ~ b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
