<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c">t</div><div class="a"><Child><b slot="x">t</b><i>t</i></Child></div><span class="a">t</span><p class="a">t</p><i class="probe"></i>

<style>
	b ~ p + .c {
		border-top-style: dotted;
	}
	span + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
