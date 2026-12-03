<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><p>t</p><section class="a"><p class="a">t</p><p class="a">t</p></section><Child><span class="c">t</span><b slot="x">t</b></Child><i class="probe"></i>

<style>
	p + .a {
		border-top-style: dotted;
	}
	section + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
