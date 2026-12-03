<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p>t</p><p>t</p>{#if on}<i>t</i><p class="a">t</p>{:else}<section>t<section class="a">t</section><span class="b">t</span></section>{#if on}<section class="b">t</section>t{/if}{/if}<b slot="x">t</b></Child><i class="a">t</i><i class="probe"></i>

<style>
	p + p + i {
		border-top-style: dotted;
	}
	p + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
