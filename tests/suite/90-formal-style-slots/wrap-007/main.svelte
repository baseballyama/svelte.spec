<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p>t</p><b slot="x">t</b></Child><span>t</span><p>t</p><i class="probe"></i>

<style>
	b ~ span ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
