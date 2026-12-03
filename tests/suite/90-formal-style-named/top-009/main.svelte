<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><section class="a"><i>t</i><i class="c">t</i>t</section><b slot="x">t</b><div class="c"><i>t</i><p>t</p></div></Child>{#if off}<section>t</section><i>t</i>{:else}<section>t</section>t{/if}<p class="a">t</p><section><span class="a">t</span><i>t</i></section><i class="probe"></i>

<style>
	b + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
