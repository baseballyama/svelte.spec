<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section>t</section><Child>t{#each [1,2] as _}<p class="a">t</p><div class="b">tt<span>t</span></div>{:else}<p class="b">t</p>{/each}<b slot="x">t</b></Child><Child>{#if on}{#if off}t<p>t</p>{/if}{/if}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	.a ~ p + div {
		border-top-style: dotted;
	}
	.a + .b + .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
