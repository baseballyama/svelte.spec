<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section><div><Child><b slot="x">t</b><i class="c">t</i></Child></div><span class="a">t</span></section><Child><section>t</section><b slot="x">t</b></Child><i class="probe"></i>

<style>
	div + span {
		border-top-style: dotted;
	}
	b ~ span ~ div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
