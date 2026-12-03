<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section>t</section><Child>t<section><Child><span>t</span><div class="c">t</div><section>t</section><b slot="x">t</b></Child></section>{#if off}<div>t</div>{:else}<p class="a">t</p><span>t</span>{/if}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	section + .a + span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
