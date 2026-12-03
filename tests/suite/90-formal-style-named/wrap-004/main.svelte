<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><section class="a"><div class="a">t</div><Child><b slot="x">t</b>t<p>t</p></Child></section><span class="a">t</span><b slot="x">t</b></Child>{#if off}<span>t</span><p class="a">t</p>{:else}<div><div>t</div></div>{/if}<p>t</p><Child><section class="c">t</section><b slot="x">t</b></Child><i class="probe"></i>

<style>
	p ~ .c {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
