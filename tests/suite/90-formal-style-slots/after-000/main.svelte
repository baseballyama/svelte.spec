<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b><p>t</p></Child><span class="a">t</span><div class="c">t</div><i class="probe"></i>

<style>
	b ~ .c ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
