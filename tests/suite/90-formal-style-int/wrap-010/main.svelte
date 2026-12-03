<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span class="b">t</span>t<Child>{#if on}<div class="a">t</div><i>t</i>{:else}<div>t</div><section>t</section>{/if}<div>t</div><b slot="x">t</b></Child><i class="probe"></i>

<style>
	i ~ .a ~ .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
